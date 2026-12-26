"""Mini Cedar authorizer in Python: the code we want to prove.

Written in a functional style (list comprehensions, no loops with state),
so that each line maps to one line of Lean.
"""
from dataclasses import dataclass
from typing import Optional


@dataclass(frozen=True)
class Request:
    principal: str
    action: str
    resource: str


@dataclass(frozen=True)
class Policy:
    id: str
    effect: str                      # "permit" or "forbid"
    principal: Optional[str] = None  # None means "any principal"
    action: Optional[str] = None
    resource: Optional[str] = None


def field_matches(want: Optional[str], got: str) -> bool:
    return want is None or want == got


def matches(p: Policy, req: Request) -> bool:
    return (field_matches(p.principal, req.principal)
            and field_matches(p.action, req.action)
            and field_matches(p.resource, req.resource))


def matching_policies(effect: str, policies: list[Policy], req: Request) -> list[str]:
    return [p.id for p in policies if p.effect == effect and matches(p, req)]


def is_authorized(req: Request, policies: list[Policy]) -> str:
    forbids = matching_policies("forbid", policies, req)
    permits = matching_policies("permit", policies, req)
    return "allow" if not forbids and permits else "deny"
    # TRY THIS: break the code. Replace the line above with
    #     return "allow" if not forbids or permits else "deny"   # bug
    # Then a matching permit wins over a matching forbid, and test_cedar.py fails.
    # Make the same change in CedarChain.lean (see the TRY THIS comments there).
