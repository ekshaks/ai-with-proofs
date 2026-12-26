/-
  Cedar chain demo: Python code → Lean code → Lean spec → Lean proof.
  A small Lean model of the Cedar authorizer (core Lean 4, no Mathlib).
  Each Lean part is a line-by-line translation of cedar_mini.py.
  Based on cedar-spec: Cedar/Spec/Authorizer.lean and Cedar/Thm/Authorization.lean.

  This file: data, code, spec, and two proofs of "forbid trumps permit":
    - the SHORT proof, which follows the English proof step by step, and
    - the AI DEFAULT proof, which Lean accepts but which is hard to read.
  Long_vs_Modular.lean has the same proof with every small step written out.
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
  -- TRY THIS: break the code. Change `&&` to `||` in the line above, and in `guard` below:
  --   if forbids.isEmpty || !permits.isEmpty then "allow" else "deny"   -- bug
  -- Then run `lake build`. The first error is at step 2a of the short proof:
  --   ⊢ permits req policies = []
  -- To make the guard false, Lean now needs permits to be empty. That is the bug.

/-! ## 3. Spec (translated from the Python test) -/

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
  -- TRY THIS (with the change in isAuthorized above): change `&&` to `||` here too,
  -- because guard mirrors the code:
  --   (forbids req policies).isEmpty || !(permits req policies).isEmpty   -- bug

-- The link: isAuthorized is "if guard then allow else deny".
-- `rfl` means both sides are the same once the names are written out.
theorem isAuthorized_eq :
    isAuthorized req policies = if guard req policies then "allow" else "deny" := rfl

-- SHORT VERSION: the proof to read first. One Lean block per English step,
-- with the English step as the comment. `grind` is Lean's automatic prover:
-- it fills in the small steps.
theorem forbid_trumps_permit (h : SomeForbidMatches req policies) :
    isAuthorized req policies = "deny" := by
  -- Given: some forbid policy p matches req. Unpack h into p and its three facts.
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  -- 1a. forbids contains p.id.
  have p_in_forbids : p.id ∈ forbids req policies := by grind [forbids, matchingPolicies]
  -- 1b. So forbids is not empty.
  have forbids_not_empty : (forbids req policies).isEmpty = false := by grind
  -- 2a. So the guard is false.
  have guard_false : guard req policies = false := by simp [guard, forbids_not_empty]
  -- 2b. So isAuthorized returns "deny".
  simp [isAuthorized_eq, guard_false]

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

/-! ## 5. Examples -/

def store : List Policy :=
  [ { id := "permit-alice-view", effect := "permit", principal := some "alice", action := some "view" },
    { id := "forbid-private",    effect := "forbid", resource := some "private.jpg" } ]

#guard isAuthorized ⟨"alice", "view", "beach.jpg"⟩   store == "allow"  -- permit, no forbid
#guard isAuthorized ⟨"alice", "view", "private.jpg"⟩ store == "deny"   -- forbid trumps permit
#guard isAuthorized ⟨"bob",   "view", "beach.jpg"⟩   store == "deny"   -- no permit

end MiniCedar
