# Python to Lean proofs

Code for the article *Prove Your Python Code with Lean: AI Proofs You Can Read*.

A small Python authorizer (a copy of the core of [Cedar](https://www.cedarpolicy.com)),
translated to Lean, with a proof of the rule "if any forbid policy matches, the answer is deny".

## Files

| File | What it is |
|---|---|
| `cedar_mini.py` | The Python code to prove. |
| `test_cedar.py` | The rule, as a plain test with `assert`. |
| `CedarChain.lean` | Start here. See below. |
| `Long_vs_Modular.lean` | The same proof with every small step written out. See below. |
| `agree_test.py` | Runs random inputs through Python and Lean, and checks that they agree. |
| `lakefile.toml`, `lean-toolchain` | Build settings and the Lean version (4.25.0). |

### `CedarChain.lean`

1. **Data:** `Request` and `Policy`, from the Python dataclasses.
2. **Code:** `fieldMatches`, `policyMatches`, `matchingPolicies` and `isAuthorized`, line by line from the Python.
3. **Spec:** `SomeForbidMatches`, from the `if` line of the Python test.
4. **Proof:**
   - The proof names `forbids`, `permits` and `guard`, which mirror the Python variables, and `isAuthorized_eq`, which links them to the code.
   - `forbid_trumps_permit`: the **short proof**. One line per English step (1a, 1b, 2a, 2b). Read this one first.
   - `forbid_trumps_permit_ai`: the **AI default proof**. Lean accepts it, but it is hard to read.
5. **Examples:** three `#guard` checks (allow, deny, deny).

### `Long_vs_Modular.lean`

It imports `CedarChain.lean`, and proves the same theorem twice more:

- `forbid_trumps_permit_long`: the **long proof**. One theorem, with the small steps that `grind` hides written out by hand.
- `forbid_trumps_permit_modular`: the **modular proof**. One lemma per step (`step1a_id_in_forbids`, `step1b_not_empty`, `step2a_guard_false`, `step2b_deny`), and a main theorem that reads like the English proof.

Compare the two to see what splitting a proof into lemmas costs and gives.

## Try it yourself

The best way to learn the process is to break the code yourself. Three steps get you running:

```bash
# 1. Install Lean
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# 2. Get the files
git clone https://github.com/ekshaks/ai-with-proofs
cd ai-with-proofs/python-lean-proofs

# 3. Check every proof
lake build
```

When Lean accepts every proof, it prints "Build completed successfully". Start with `CedarChain.lean`, then read `Long_vs_Modular.lean`. To see the proof objects at each line, open a file in VS Code with the **Lean 4** extension, and put the cursor on a line. The Infoview panel shows what is known, and what is still to show (after `⊢`).

Run the Python side too:

```bash
python3 test_cedar.py        # the plain test
python3 agree_test.py 500    # Python and Lean agree on 500 random inputs
```

Then break the code. In `CedarChain.lean`, change `&&` to `||` in `isAuthorized` and in `guard`, and run `lake build` again. The first error is at step 2a of the short proof:

```text
error: unsolved goals
...
forbids_not_empty : (forbids req policies).isEmpty = false
⊢ permits req policies = []
```

Lean says that, to make the guard false, `permits` must now be empty. That is the bug: a matching permit now wins over a matching forbid. Lean also reports errors further down, because the AI default proof and the examples break too.

To learn more: [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/) and [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/).
