/-
  The same proof of "forbid trumps permit" as the SHORT version in CedarChain.lean,
  with the small steps that `grind` hides written out by hand.
    - LONG version: one theorem, every small step inside it.
    - MODULAR version: one lemma per step. The main theorem reads like the English proof.
  Compare the two to see the cost and the benefit of splitting a proof into lemmas.
-/
import CedarChain

namespace MiniCedar

variable {req : Request} {policies : List Policy}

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

end MiniCedar
