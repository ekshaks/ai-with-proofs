"""Differential test: do the Python code and the Lean code give the same answers?

Makes random requests and policy lists, computes the Python answer, and writes
one Lean `#guard` per case after the Lean definitions. Lean must accept every guard.
Run: python3 agree_test.py [number_of_cases]   (needs `lean` on PATH, or set LEAN)
"""
import os, random, subprocess, sys, tempfile, pathlib
from cedar_mini import Policy, Request, is_authorized

N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
rng = random.Random(42)
NAMES, ACTIONS, FILES = ["alice", "bob"], ["view", "delete"], ["beach.jpg", "private.jpg"]

def opt(xs):
    return rng.choice([None] + xs)

def lean_opt(v):
    return "none" if v is None else f'some "{v}"'

def lean_policy(p):
    return (f'{{ id := "{p.id}", effect := "{p.effect}", principal := {lean_opt(p.principal)}, '
            f'action := {lean_opt(p.action)}, resource := {lean_opt(p.resource)} }}')

here = pathlib.Path(__file__).parent
lean_src = (here / "CedarChain.lean").read_text().replace("end MiniCedar", "")
guards = []
for i in range(N):
    pols = [Policy(f"p{j}", rng.choice(["permit", "forbid"]), opt(NAMES), opt(ACTIONS), opt(FILES))
            for j in range(rng.randint(0, 4))]
    req = Request(rng.choice(NAMES), rng.choice(ACTIONS), rng.choice(FILES))
    want = is_authorized(req, pols)
    guards.append(f'#guard isAuthorized ⟨"{req.principal}", "{req.action}", "{req.resource}"⟩ '
                  f'[{", ".join(lean_policy(p) for p in pols)}] == "{want}"')

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
    f.write(lean_src + "\n" + "\n".join(guards) + "\nend MiniCedar\n")
out = subprocess.run([os.environ.get("LEAN", "lean"), f.name], capture_output=True, text=True)
fails = out.stdout.count("error")
allow = sum('"allow"' in g.rsplit("==", 1)[1] for g in guards)
print(f"{N} random cases ({allow} allow, {N - allow} deny): "
      + ("Python and Lean agree on all." if out.returncode == 0 else f"{fails} disagree.\n{out.stdout[:2000]}"))
sys.exit(out.returncode)
