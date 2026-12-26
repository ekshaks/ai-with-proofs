"""The developer's spec, as a plain test. Run: python3 test_cedar.py"""
from cedar_mini import Policy, Request, is_authorized, matches


# Spec: if any forbid policy matches the request, the answer is "deny".
def check_forbid_trumps_permit(req, policies):
    if any(p.effect == "forbid" and matches(p, req) for p in policies):
        assert is_authorized(req, policies) == "deny"


store = [
    Policy("permit-alice-view", "permit", principal="alice", action="view"),
    Policy("forbid-private", "forbid", resource="private.jpg"),
]
requests = [
    Request("alice", "view", "beach.jpg"),    # permit, no forbid: allow
    Request("alice", "view", "private.jpg"),  # permit and forbid: deny
    Request("bob", "view", "beach.jpg"),      # no permit: deny
]

if __name__ == "__main__":
    for req in requests:
        check_forbid_trumps_permit(req, store)
    print(f"{len(requests)} checks passed.")
