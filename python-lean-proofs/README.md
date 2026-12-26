# Python to Lean proofs

Code for the article *Prove Your Python Code with Lean: AI Proofs You Can Read*.

A small Python authorizer (a copy of the core of [Cedar](https://www.cedarpolicy.com)),
translated to Lean, with a proof of the rule "if any forbid policy matches, the answer is deny".

| File | What it is |
|---|---|
| `cedar_mini.py` | The Python code to prove. |
| `test_cedar.py` | The rule, as a plain test with `assert`. |
| `CedarChain.lean` | Lean code, Lean spec, and four proofs: AI default, short, long and modular. |
| `agree_test.py` | Runs random inputs through Python and Lean, and checks that they agree. |
| `lean-toolchain` | The Lean version (4.25.0). |

## Run it

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # install Lean
lean CedarChain.lean                                     # no output: every proof passes
python3 test_cedar.py                                    # the plain test
python3 agree_test.py 500                                # Python and Lean agree
```

## Break it

Change `&&` to `||` in `isAuthorized` and in `guard`, then run `lean CedarChain.lean` again.
Lean stops at step 2a and says that `permits` must be empty.
