/-
  Cedar chain demo: Python code → Lean code → Lean spec → Lean proof.
  A small Lean model of the Cedar authorizer (core Lean 4, no Mathlib).
  Each Lean part is a line-by-line translation of cedar_mini.py.
  Based on cedar-spec: Cedar/Spec/Authorizer.lean and Cedar/Thm/Authorization.lean.
-/

namespace MiniCedar

/-! ## 1. Data -/

-- In English: a request asks "may this principal take this action on this resource?"
structure Request where
  principal : String
  action    : String
  resource  : String

-- In English: a policy permits or forbids. Each field it sets must match;
-- `none` means "any".
structure Policy where
  id        : String
  effect    : String               -- "permit" or "forbid"
  principal : Option String := none
  action    : Option String := none
  resource  : Option String := none

/-! ## 2. Code (translated from Python) -/

-- In English: a field matches when the policy does not set it, or sets it to the same value.
def fieldMatches (want : Option String) (got : String) : Bool :=
  want.isNone || want == some got

-- In English: a policy matches when all three fields match the request.
def policyMatches (p : Policy) (req : Request) : Bool :=
  fieldMatches p.principal req.principal &&
  fieldMatches p.action req.action &&
  fieldMatches p.resource req.resource

-- In English: the ids of the policies with this effect that match the request.
def matchingPolicies (effect : String) (policies : List Policy) (req : Request) : List String :=
  policies.filterMap fun p =>
    if p.effect = effect ∧ policyMatches p req = true then some p.id else none

-- In English: allow only when no forbid matches and at least one permit matches.
def isAuthorized (req : Request) (policies : List Policy) : String :=
  let forbids := matchingPolicies "forbid" policies req
  let permits := matchingPolicies "permit" policies req
  if forbids.isEmpty && !permits.isEmpty then "allow" else "deny"

/-! ## 3. Spec (translated from the Python property test) -/

-- In English: "some forbid policy in the list matches the request".
def SomeForbidMatches (req : Request) (policies : List Policy) : Prop :=
  ∃ p ∈ policies, p.effect = "forbid" ∧ policyMatches p req = true

/-! ## 4. Proof

  Three rules keep the proofs short:
  - Name what the code names: forbids, permits and guard name parts of isAuthorized.
  - Declare shared inputs once: `variable` below gives every theorem req and policies.
  - Let Lean infer the obvious: arguments in { } are worked out by Lean, not passed.
-/

variable {req : Request} {policies : List Policy}

-- Proof names for parts of isAuthorized. The code above does not change.
-- forbids and permits are the two `let` lines; guard is the `if` test.
def forbids (req : Request) (policies : List Policy) : List String :=
  matchingPolicies "forbid" policies req

def permits (req : Request) (policies : List Policy) : List String :=
  matchingPolicies "permit" policies req

def guard (req : Request) (policies : List Policy) : Bool :=
  (forbids req policies).isEmpty && !(permits req policies).isEmpty

-- The link: isAuthorized is "if guard then allow else deny".
-- `rfl` means both sides are the same once the names are written out.
theorem isAuthorized_eq :
    isAuthorized req policies = if guard req policies then "allow" else "deny" := rfl

-- AI DEFAULT VERSION: what you may get if you ask an AI for "a proof" with no rules.
-- Lean accepts it, but the four steps of the English proof are hard to see.
theorem forbid_trumps_permit_ai (req : Request) (policies : List Policy)
    (h : SomeForbidMatches req policies) : isAuthorized req policies = "deny" := by
  obtain ⟨p, hmem, heff, hsat⟩ := h
  simp only [isAuthorized, matchingPolicies]
  split
  · next h =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    have := List.filterMap_eq_nil_iff.mp h1 p hmem
    simp_all
  · rfl

-- LONG VERSION: the four steps of the short version, in code order,
-- with every small step written out by hand instead of left to `grind`.
-- Step 0. Given: some forbid policy matches req (named input h).
theorem forbid_trumps_permit_long (h : SomeForbidMatches req policies) :
    isAuthorized req policies = "deny" := by
  -- h is the tuple (p, p ∈ policies, p.effect = "forbid", policyMatches p req = true).
  -- `obtain` unpacks it, like  p, p_in_list, p_is_forbid, p_matches = h  in Python.
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  -- Step 1a. forbids contains p.id.
  have p_in_forbids : p.id ∈ forbids req policies := by
    -- Write out forbids (a filterMap). "x is in the result" means:
    -- some q in the list passes the if test and gives x.
    simp only [forbids, matchingPolicies, List.mem_filterMap]
    -- That q is p itself: p is in the list, and it passes the test
    -- because it is a forbid policy and it matches. So it gives p.id.
    exact ⟨p, p_in_list, by simp [p_is_forbid, p_matches]⟩
  -- Step 1b. So forbids is not empty.
  have forbids_not_empty : (forbids req policies).isEmpty = false := by
    -- A list has one of two shapes: [] or (first :: rest). Check each one.
    cases hlist : forbids req policies with
    -- Shape []: not possible, because p_in_forbids says p.id is in the list.
    | nil => simp [hlist] at p_in_forbids
    -- Shape (first :: rest): isEmpty is false, by its definition.
    | cons _ _ => rfl
  -- Step 2a. So the guard is false, because "false and anything" is false.
  have guard_false : guard req policies = false := by
    simp [guard, forbids_not_empty]
  -- Step 2b. So isAuthorized returns "deny":
  -- its body is "if guard then allow else deny", and the guard is false.
  simp [isAuthorized_eq, guard_false]

-- MODULAR VERSION: the short proof as an outline, with one lemma per step.
-- Each lemma holds the detail of one step. Lean needs the lemmas first,
-- so read the main theorem (forbid_trumps_permit_modular) first, then each lemma.

-- Step 1a lemma. If policy p is in the list, is a forbid policy, and matches
-- the request, then forbids contains p's id.
theorem step1a_id_in_forbids {p : Policy} (p_in_list : p ∈ policies)
    (p_is_forbid : p.effect = "forbid") (p_matches : policyMatches p req = true) :
    p.id ∈ forbids req policies := by
  -- forbids is built like a list comprehension. So "p.id is in forbids" means:
  -- some policy in the list is a forbid policy, matches, and has id p.id.
  simp only [forbids, matchingPolicies, List.mem_filterMap]
  -- p itself is that policy: it is in the list, is a forbid policy, and matches.
  exact ⟨p, p_in_list, by simp [p_is_forbid, p_matches]⟩

-- Step 1b lemma. If a list contains an item, the list is not empty.
theorem step1b_not_empty {x : String} {l : List String} (x_in_l : x ∈ l) :
    l.isEmpty = false := by
  -- A list is either empty, or has a first item. Check both cases.
  cases l with
  -- Empty: not possible, because x is in the list.
  | nil => simp at x_in_l
  -- Has a first item: then it is not empty.
  | cons _ _ => rfl

-- Step 2a lemma. If forbids is not empty, the guard is false.
theorem step2a_guard_false (forbids_not_empty : (forbids req policies).isEmpty = false) :
    guard req policies = false := by
  -- The guard needs forbids to be empty. It is not, so the guard is false.
  simp [guard, forbids_not_empty]

-- Step 2b lemma. If the guard is false, isAuthorized returns "deny".
theorem step2b_deny (guard_false : guard req policies = false) :
    isAuthorized req policies = "deny" := by
  -- isAuthorized returns "allow" only if the guard is true. It is false, so "deny".
  simp [isAuthorized_eq, guard_false]

-- Main theorem: the short proof, with a lemma name in place of each `grind`.
theorem forbid_trumps_permit_modular (h : SomeForbidMatches req policies) :
    isAuthorized req policies = "deny" := by
  -- Given: unpack h into p and its three facts.
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  -- 1a. forbids contains p.id.
  have p_in_forbids := step1a_id_in_forbids p_in_list p_is_forbid p_matches
  -- 1b. So forbids is not empty.
  have forbids_not_empty := step1b_not_empty p_in_forbids
  -- 2a. So the guard is false.
  have guard_false := step2a_guard_false forbids_not_empty
  -- 2b. So isAuthorized returns "deny".
  exact step2b_deny guard_false

-- SHORT VERSION: the proof to show first. It follows the code of isAuthorized,
-- one Lean block per English step. `grind` is Lean's automatic prover:
-- it fills in the small steps.
theorem forbid_trumps_permit (h : SomeForbidMatches req policies) :
    isAuthorized req policies = "deny" := by
  -- Given: some forbid policy p matches req.
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  -- 1a. forbids keeps the id of every forbid policy that matches. So it contains p.id.
  have p_in_forbids : p.id ∈ forbids req policies := by
    grind [forbids, matchingPolicies]
  -- 1b. So forbids is not empty.
  have forbids_not_empty : (forbids req policies).isEmpty = false := by
    grind
  -- 2a. So the guard "forbids is empty and permits is not empty" is false.
  have guard_false : guard req policies = false := by
    simp [guard, forbids_not_empty]
  -- 2b. So isAuthorized returns "deny".
  simp [isAuthorized_eq, guard_false]

/-! ## 5. Examples -/

def store : List Policy :=
  [ { id := "permit-alice-view", effect := "permit", principal := some "alice", action := some "view" },
    { id := "forbid-private",    effect := "forbid", resource := some "private.jpg" } ]

#guard isAuthorized ⟨"alice", "view", "beach.jpg"⟩   store == "allow"  -- permit, no forbid
#guard isAuthorized ⟨"alice", "view", "private.jpg"⟩ store == "deny"   -- forbid trumps permit
#guard isAuthorized ⟨"bob",   "view", "beach.jpg"⟩   store == "deny"   -- no permit

end MiniCedar
