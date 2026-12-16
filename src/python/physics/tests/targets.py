"""Targets in the tests (procedure, rule 14, 15 Dec).

Every published or measured target a run compares with is a test that states the TARGET itself, e.g. "the families' mass
ratios come from the package". A target the package does not reach is marked `expected_failure(reason)`: its body states
the target and must fail; the mark carries the reason; it turns green (and the mark must go) when the target is reached.
A miss is never written as a passing test that asserts the miss. Facts about the package's own numbers may pass.

    from physics.tests.targets import expected_failure, run_module

    @expected_failure("the modem splits the families two and one only (run 2602)")
    def test_the_family_mass_ratios_come_from_the_package() -> None:
        ...

    def main() -> int:
        return run_module(globals())
"""
from __future__ import annotations

import sys
import traceback
from typing import Callable

MARK = "_expected_failure_reason"


class TargetReached(AssertionError):
    """Raised by a marked test whose body passes: the target is reached and its mark must go (tools/targets_watch.py
    reports it as REACHED)."""


def expected_failure(reason: str | Callable[[], str]) -> Callable[[Callable[[], None]], Callable[[], str]]:
    """Mark a target the package does not reach. The wrapped test returns 'expected failure: <reason>' when its body
    fails; a body that passes raises, so a target that is reached is seen and its mark removed."""
    def wrap(fn: Callable[[], None]) -> Callable[[], str]:
        def run() -> str:
            try:
                fn()
            except (AssertionError, AttributeError, ImportError, ValueError, NotImplementedError):
                msg = reason() if callable(reason) else reason
                return "expected failure: " + msg
            msg = reason() if callable(reason) else reason
            raise TargetReached(f"{fn.__name__} passes: the target is reached, remove its expected-failure mark ({msg})")
        run.__name__, run.__doc__ = fn.__name__, fn.__doc__
        setattr(run, MARK, reason)
        return run
    return wrap


def run_module(namespace: dict) -> int:
    """Run every test_ function of a module: 'ok', 'xfail' (with the reason) or 'FAIL'; exit 1 on any FAIL."""
    failed = 0
    for k, t in list(namespace.items()):
        if k.startswith("test_") and callable(t):
            try:
                out = t()
                if isinstance(out, str) and out.startswith("expected failure"):
                    print("xfail", k, "--", out[len("expected failure: "):], flush=True)
                else:
                    print("ok", k, flush=True)
            except Exception:
                failed += 1
                print("FAIL", k, flush=True)
                traceback.print_exc(limit=2, file=sys.stdout)
    return 1 if failed else 0
