---
title: "Prove Your Python Code with Lean: AI Proofs You Can Read"
date: 2026-12-26
excerpt: Formal verification for Python developers, step by step. Go from a Python test to a Lean proof that AI writes and you can actually read.
tags: [lean, formal-verification, python, rust, typescript, ai]
cover: /static/images/writings/prove-python-code-with-lean/fig1-process.svg
draft: true
---

## 1. A test checks some inputs. A proof checks all of them.

Say you have a small Python function. You can read it in ten seconds. It decides if a user may do an action on a file.

You also wrote a test for it, and the test passes. But a test checks only the inputs that you tried. It tells you nothing about the inputs that you did not try.

A proof does. A proof says: for every possible input, this is true. Lean is a popular tool for proofs. It is a programming language, and it checks each proof like a compiler checks types.

So here is a tempting idea. Give your code and your test to Claude or Codex. Ask for a Lean spec, Lean code and a Lean proof. You get all three back, and Lean says "proved". The proof can look like this:

```lean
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
```

Lean accepts it. But can you see the idea in it? Most reviewers cannot. The idea behind this proof is simple, and you will see it in section 4. In this Lean, it is hidden. And if you cannot read the proof, you cannot tell what it proves.

To get a proof that makes sense, you must make it in a controlled way. This article shows you that process, end to end, on real code.

**Who this is for:** Python developers who use AI to write code, and want more trust than tests give. You need no maths and no Lean.

## 2. From Python test to Lean proof: the process

So let us do it properly, on one small example. Our example is a small copy of [Cedar](https://www.cedarpolicy.com). Cedar is the open-source access-control language from AWS. Each policy either permits or forbids a request. We want to prove one rule: **if any forbid policy matches, the answer is deny.** Cedar calls it "forbid trumps permit".

```python
def matching_policies(effect, policies, req):
    return [p.id for p in policies if p.effect == effect and matches(p, req)]

def is_authorized(req, policies):
    forbids = matching_policies("forbid", policies, req)
    permits = matching_policies("permit", policies, req)
    return "allow" if not forbids and permits else "deny"
```

And the test, with a plain `assert`:

```python
def check_forbid_trumps_permit(req, policies):
    if any(p.effect == "forbid" and matches(p, req) for p in policies):
        assert is_authorized(req, policies) == "deny"
```

Why start from Python, and not from Lean? Because you ship Python. If the chain does not start from your code, the proof is about some other program. Starting from your code also shows you each place where trust can break. The same is true if you ship Rust or TypeScript: start from that code, and use the same steps.

Here is the process. We follow it for the rest of the article.

1. Translate the Python code to Lean code.
2. Translate the Python test to a Lean spec.
3. Write the proof in plain English. (Section 4 explains why.)
4. Have AI write the Lean proof, so that it follows the English proof.
5. Split the Lean proof into one small lemma per step.

![The process: Python code and test, then Lean code and spec, then an English proof, then a Lean proof. You check the first two links, and Lean checks the last one](/static/images/writings/prove-python-code-with-lean/fig1-process.svg)

## 3. Translate to Lean

The first two steps are translations. Let us start with the code.

We wrote the Python in a functional style. It has no loops and no variables that change. That is on purpose: each Python line then maps to one Lean line.

| Python | Lean |
|---|---|
| `@dataclass` | `structure` |
| `Optional[str]` | `Option String` |
| `[p.id for p in policies if ...]` | `policies.filterMap ...` |
| `x and y`, `x or y` | `x && y`, `x \|\| y` |
| `a if cond else b` | `if cond then a else b` |

Here is `is_authorized` in Lean. Compare it with the Python in section 2: it has the same shape.

```lean
def isAuthorized (req : Request) (policies : List Policy) : String :=
  let forbids := matchingPolicies "forbid" policies req
  let permits := matchingPolicies "permit" policies req
  if forbids.isEmpty && !permits.isEmpty then "allow" else "deny"
```

The code was the easy part. Now the test. In Lean, it becomes a *spec*: a statement that must be true for every input. `any(...)` becomes "there exists", written `∃`.

```lean
def SomeForbidMatches (req : Request) (policies : List Policy) : Prop :=
  ∃ p ∈ policies, p.effect = "forbid" ∧ policyMatches p req = true
```

Read it aloud: "there is a `p` in `policies` that is a forbid policy and that matches." That is the `if` line of the test. The `assert` line becomes the claim of the theorem: `isAuthorized req policies = "deny"`.

Now we have the code and the spec in Lean. From here on, we work in Lean only. But before we write any Lean proof, we take a step back.

## 4. Write the proof in English first

Before you ask for any Lean, write the proof in plain words, the way you would explain it to a colleague. Follow the code from top to bottom.

1. **First line of `is_authorized`.**
    - a. `forbids` keeps the id of every forbid policy that matches. Our `p` is one, so `forbids` contains `p.id`.
    - b. So `forbids` is not empty.
2. **Last line of `is_authorized`.**
    - a. The guard "`forbids` is empty and `permits` is not empty" is false.
    - b. So the function returns `"deny"`.

Why do this first? Remember the proof in section 1. The English proof fixes that problem in two ways. First, you can check it like a code review, in about a minute. Second, it gives the Lean proof a shape. We ask the AI for a Lean proof with these four steps, in this order, and nothing more. Then you can read the Lean one step at a time, against an English step that you already trust.

The key idea is in step 2a. "Allow" needs two things, and one of them is "no forbid matched". The other steps are bookkeeping.

So we have a proof that you trust. Next, the AI turns it into Lean. But you must be able to read that Lean, to check that it follows your steps. So first, a short lesson in how to read it.

## 5. How to read Lean: proof objects in, proof objects out

Let us build up to Lean from something you already use: type hints.

**Step 1: a type checker checks every input.** Take `def f(x: int) -> str`. A type checker does not run `f`. It reads the body, and confirms that for *every* int, `f` returns a str.

**Step 2: in Lean, a type can be a statement.** `p.id ∈ forbids req policies` is a type. A value of that type is evidence that the statement is true. We call it a *proof object*. You cannot build one for a false statement, just as you cannot return a str from a function that only has ints to work with.

**Step 3: so a theorem is a function signature.** In Python-like code, our theorem says:

```python
def forbid_trumps_permit(h: SomeForbidMatches) -> Proof[is_authorized(req, policies) == "deny"]:
    ...
```

The input `h` is evidence for the given fact: a forbid policy matches the request. The output is evidence for the claim: `is_authorized` returns `"deny"`. If the body type-checks, the claim is true for every input, because that is what a type checker guarantees.

**Step 4: the body builds the output, one step at a time.** Each step takes the evidence that we already have, and makes a new piece. The steps are the four steps of the English proof:

![Proof objects flow through the steps: h, then p and its three facts, then p_in_forbids, forbids_not_empty, guard_false, and the result](/static/images/writings/prove-python-code-with-lean/fig2-proof-objects.svg)

**Step 5: three words do all the work.** You will meet them in this order in the proof.

- **`obtain` unpacks a tuple.** `h` says "there is a forbid policy that matches". Evidence for "there is" is a tuple: the policy `p`, plus evidence for each fact about it. So `obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h` is like `p, p_in_list, p_is_forbid, p_matches = h` in Python.
- **`have` names a new piece of evidence.** `have p_in_forbids : p.id ∈ forbids req policies := ...` is like a local variable with a type hint. The type is the fact. The part after `:=` builds it.
- **`by simp` and `by grind` build the evidence for you.** They are small automatic provers. `simp` rewrites the goal with the rules that you list. `grind` writes out definitions and combines known facts until the goal is proved.

**Step 6: the editor keeps track for you.** You do not have to hold the evidence in your head. At each line, the editor lists what you have, and, after `⊢`, what this step must still make:

![The Lean editor panel at step 2a: the known proof objects, and the goal after the turnstile symbol](/static/images/writings/prove-python-code-with-lean/fig4-infoview.svg)

That is all you need to read the proof in the next section.

## 6. AI-written proofs you can actually read

Now you can read Lean. So let us get the proof. You do not write it by hand. An AI writes it, but to your rules. Here is the kind of prompt to use:

```text
Write a Lean 4 proof of forbid_trumps_permit for the code in CedarChain.lean.
Follow this English proof exactly: one block per step, in the same order,
with the step as a comment above its block.

  1a. forbids keeps the id of every forbid policy that matches, so it contains p.id.
  1b. So forbids is not empty.
  2a. So the guard "forbids is empty and permits is not empty" is false.
  2b. So isAuthorized returns "deny".

Rules:
- Use the names from the Python code: forbids, permits, guard. Define them in
  the proof section only, and link them to isAuthorized with one rfl lemma.
  Do not change the code.
- Give each proof object a name that says what it proves, such as p_in_list.
- Take the given fact as a named input h, not with intro.
- Keep each block to one line. Use grind or simp for the small steps.
- Compile with Lean and fix all errors. No sorry.
```

Here is what it gave back. Compare it with the proof in section 1. The AI did the same work, but the shape is now yours.

```lean
theorem forbid_trumps_permit (h : SomeForbidMatches req policies) :
    isAuthorized req policies = "deny" := by
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  -- 1a. forbids contains p.id.
  have p_in_forbids : p.id ∈ forbids req policies := by grind [forbids, matchingPolicies]
  -- 1b. So forbids is not empty.
  have forbids_not_empty : (forbids req policies).isEmpty = false := by grind
  -- 2a. So the guard is false.
  have guard_false : guard req policies = false := by simp [guard, forbids_not_empty]
  -- 2b. So isAuthorized returns "deny".
  simp [isAuthorized_eq, guard_false]
```

![Each English step next to its Lean block](/static/images/writings/prove-python-code-with-lean/fig3-steps-to-lean.svg)

This is the only full proof in the article. Later sections show only the parts that change.

Two of the rules do most of the work.

**Readable names.** Without the rule, the AI uses names like `hmem` and `heff`, as in section 1. With it, you get `p_in_list` and `p_is_forbid`. The name says what the proof object proves.

**Proof names that mirror the Python.** The Python has `forbids` and `permits`. The proof uses the same names, and adds `guard` for the `if` test. They live in the proof section only, so the code does not change. One line links them to the code:

```lean
theorem isAuthorized_eq :
    isAuthorized req policies = if guard req policies then "allow" else "deny" := rfl
```

`rfl` tells Lean: the two sides are the same once you write out the names. Lean checks that, and it is the whole proof of this line.

**What `grind` hides.** *This part has more detail. Skim it if you trust `grind`.* You may want to see the small steps once. So we also asked for a long version, with each step written out by hand. Most of its lines are `simp` lines, and each one does one of three things:

- write out a name (replace `forbids` with its body),
- put in a fact that we already have (`forbids_not_empty`),
- let basic logic finish (`false && x` is `false`).

Step 1b is the nicest one to see. It is a `match` on the list. A list is either `[]` or a first item plus the rest. The `[]` case is impossible, because we know that `p.id` is in the list. The other case is not empty, by definition.

## 7. Make it modular

The long proof shows every step, but it is long, and the four English steps get lost in it again. So we split it: one lemma per step. The main theorem then reads exactly like the English proof.

```lean
  obtain ⟨p, p_in_list, p_is_forbid, p_matches⟩ := h
  have p_in_forbids      := step1a_id_in_forbids p_in_list p_is_forbid p_matches
  have forbids_not_empty := step1b_not_empty p_in_forbids
  have guard_false       := step2a_guard_false forbids_not_empty
  exact step2b_deny guard_false
```

Why split it? You can read and check each step alone. When a step fails, Lean points to one small lemma. And other proofs can use the lemmas again, for example to prove facts about `permits`. The next section shows the second point in action.

## 8. Break the code, and watch the proof fail

So far, Lean said "yes" each time. But a proof that always passes would be worthless. So let us add a bug and see what Lean does.

Change one word. Replace `and` with `or` in the last line:

```python
    return "allow" if not forbids or permits else "deny"   # bug
```

Make the same change in the Lean code, and in `guard`, because `guard` mirrors the code. Now a request with a matching forbid and a matching permit gets "allow". Our test from section 2 catches this, because one of its three examples has both. A test with other examples would miss it. Lean catches it with no examples at all:

```text
error: unsolved goals
req : Request
policies : List Policy
p : Policy
p_in_list : p ∈ policies
p_is_forbid : p.effect = "forbid"
p_matches : policyMatches p req = true
p_in_forbids : p.id ∈ forbids req policies
forbids_not_empty : (forbids req policies).isEmpty = false
⊢ permits req policies = []
```

Here is how to read it, step by step:

1. **Where:** Lean points at the line of step 2a, "the guard is false".
2. **What it has:** the lines above `⊢` are our proof objects. They include `forbids_not_empty`, so steps 1a and 1b still pass.
3. **What it needs:** the line after `⊢`. To make the guard false, Lean now needs `permits` to be empty.
4. **Why:** with `or`, a non-empty `forbids` is no longer enough. The guard is false only if no permit matches.

So the error names the bug: a matching permit now wins over a matching forbid. And it points at step 2a, the key idea from section 4.

## 9. The logical jumps we made

We have seen Lean catch a bug. So can we now trust the code fully? Not quite. Lean checked every step of the proof. But on the way, we made two logical jumps that Lean did not check.

- **Python code to Lean code.** We matched them by eye, line by line. Then we ran 500 random inputs through both, and they agreed. That is a test, not a proof. It works here because the Python is functional in style.
- **Python test to Lean spec.** We also matched these by eye. That works for a one-line spec. It does not work in general. A larger spec needs its own review: translate it back to English, and check examples that it allows and rejects.

And one limit applies to every proof: if the spec is wrong, the proof does not help. Lean proves that the code does what the spec says. It cannot tell you that the spec says what you want.

Real Cedar uses the same method. The Cedar team proves its theorems about a Lean model, and checks its Rust code against that model with random tests.

### What about larger code?

The same process works, with two changes.

- **Keep the rules for the AI.** Tell it to follow your English proof, to make one lemma per step, and to mirror the names in your code. On large code, this is the only way to keep each proof small enough to read.
- **Expect more work for imperative code.** Our code is functional, so each line maps to one Lean line. Code with loops and changing variables needs a *loop invariant*: a fact that stays true on each pass of the loop. Someone must guess the invariant, and proofs about it are longer and harder to read.

## 10. Other tools, and when to use them

Everything so far used Lean. But Lean is not the only choice, and for some jobs another tool is better. *Skim the table, and read the row for the language you ship.*

| Tool | What it does | Use it when |
|---|---|---|
| **Lean** | You prove theorems about a model of your code. | You want proofs that you can read step by step, as in this article. AI tools are also strong at Lean. |
| **[Dafny](https://dafny.org)** | You write the code with `requires` and `ensures` lines, and a solver proves them automatically. It compiles to Python, Java, Go and other languages. | You can write new code in Dafny, and you want proofs with little manual work. |
| **[Nagini](https://github.com/marcoeilers/nagini)** | It checks contracts on your real Python code, written in Python syntax. | You must verify the Python itself, with no translation step. It supports only part of Python. |
| **[Verus](https://github.com/verus-lang/verus)** | It checks contracts on your real Rust code. | You ship Rust and want proofs about that code. |
| **[Hypothesis](https://hypothesis.readthedocs.io)** | It runs your test on many random inputs. | You want more confidence than hand-picked tests, but not a proof. |

The trade-off is the same across the table. Automatic tools need less work from you, but when a proof fails, they tell you less about why. Lean asks for more structure, and gives you a proof that you can read.

## 11. Try it yourself

That is the whole process. The best way to learn it is to break the code yourself, as in section 8. Three steps get you running:

```bash
# 1. Install Lean
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# 2. Get the files
git clone https://github.com/ekshaks/ai-with-proofs
cd ai-with-proofs/python-lean-proofs

# 3. Check every proof
lake build
```

The files are also on [GitHub](https://github.com/ekshaks/ai-with-proofs/tree/main/python-lean-proofs).

When Lean accepts every proof, it prints "Build completed successfully". The folder has two Lean files. Start with `CedarChain.lean`: it has the code, the spec, the short proof from section 6 and the AI default proof from section 1. `Long_vs_Modular.lean` has the long and modular proofs from sections 6 and 7. To see the proof objects at each line, open a file in VS Code with the **Lean 4** extension, and put the cursor on a line, as in section 5.

Then try section 8 yourself: in `CedarChain.lean`, change `&&` to `||` in `isAuthorized` and in `guard`, and run `lake build` again. The first error is the one from section 8. Lean also reports errors further down, because the AI default proof and the examples break too. Run `python3 agree_test.py` to compare Python and Lean on random inputs.

- [The interactive page](/static/writings/prove-python-code-with-lean/explainer.html) steps through the whole chain, from Python to proof.
- To learn more: [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/) and [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/).
