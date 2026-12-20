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

What counts as the miss (18 Dec, after run 2796). An expected failure is a target not reached, and only that; a marked
test that crashes is a FAIL like any other test. The body's failure is the miss when it is
  1. an AssertionError raised in a file of the tests: the test's own statement of the target fails (an assertion that
     fails inside the package is the package's own guard, a crash); or
  2. the test's own line naming a thing of the package that is not there yet: an import of a physics module, or an
     attribute of a physics module, that does not exist, raised in a file of the tests (an import that fails inside the
     package, an attribute missing on a value, a module from outside the package: crashes); or
  3. a NotImplementedError: the package says itself that the thing is not built.
Nothing else: a KeyError, ZeroDivisionError, RuntimeError, ValueError, TypeError ... is a FAIL wherever it is raised.
Where the package refuses with an exception of its own (echoes: ValueError "no surface outside the clock's stop") and
that refusal is the miss, the test says so at the one call, and the refusal becomes the test's assertion:

    with refused(ValueError):
        dt = echoes.echo_delay_seconds(...)
"""
from __future__ import annotations

import contextlib
import pathlib
import sys
import traceback
import types
from typing import Callable, Iterator

MARK = "_expected_failure_reason"
TESTS = pathlib.Path(__file__).resolve().parent
PACKAGE = __name__.split(".")[0]


class TargetReached(AssertionError):
    """Raised by a marked test whose body passes: the target is reached and its mark must go (tools/targets_watch.py
    reports it as REACHED)."""


def _of_the_package(name: object) -> bool:
    return isinstance(name, str) and name.split(".")[0] == PACKAGE


def is_the_miss(e: BaseException) -> bool:
    """Is this failure of a marked test's body the target not reached (the module's docstring, 1 to 3), and not a
    crash?"""
    if isinstance(e, TargetReached):
        return False                    # a marked test called inside another: reached is reached
    if isinstance(e, NotImplementedError):
        return True
    tb = e.__traceback__
    while tb is not None and tb.tb_next is not None:
        tb = tb.tb_next
    raised_in = pathlib.Path(tb.tb_frame.f_code.co_filename).resolve() if tb is not None else None
    if raised_in is None or TESTS not in raised_in.parents:
        return False
    if isinstance(e, AssertionError):
        return True
    if isinstance(e, ImportError):
        return _of_the_package(e.name)
    if isinstance(e, AttributeError):
        return isinstance(e.obj, types.ModuleType) and _of_the_package(e.obj.__name__)
    return False


@contextlib.contextmanager
def refused(*kinds: type[BaseException]) -> Iterator[None]:
    """Inside a marked test: the package's refusal of this call, by an exception of one of `kinds`, is the miss. It is
    turned into the test's assertion; any other exception stays a crash."""
    assert kinds, "name the exception the package refuses with"
    try:
        yield
    except kinds as e:
        raise AssertionError(f"the package refuses: {type(e).__name__}: {e}") from e


def expected_failure(reason: str | Callable[[], str]) -> Callable[[Callable[[], None]], Callable[[], str]]:
    """Mark a target the package does not reach. The wrapped test returns 'expected failure: <reason>' when its body
    fails as a miss (is_the_miss); a body that passes raises TargetReached, so a target that is reached is seen and its
    mark removed; a body that crashes raises its own exception, a FAIL."""
    def wrap(fn: Callable[[], None]) -> Callable[[], str]:
        def run() -> str:
            try:
                fn()
            except Exception as e:
                if not is_the_miss(e):
                    raise
                msg = reason() if callable(reason) else reason
                return "expected failure: " + msg
            msg = reason() if callable(reason) else reason
            raise TargetReached(f"{fn.__name__} passes: the target is reached, remove its expected-failure mark ({msg})")
        run.__name__, run.__doc__ = fn.__name__, fn.__doc__
        setattr(run, MARK, reason)
        return run
    return wrap


def same_up_to_rounding(a: object, b: object, rel: float = 1e-9) -> bool:  # number: numerics: stored floats against live ones across processors
    """a and b alike in shape, keys, strings and whole numbers, their floats equal to rel: a stored table against the
    package's live one, which differ in the last digits from one processor to another."""
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same_up_to_rounding(a[k], b[k], rel) for k in a)
    if isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
        return len(a) == len(b) and all(same_up_to_rounding(x, y, rel) for x, y in zip(a, b))
    if isinstance(a, float) or isinstance(b, float):
        if isinstance(a, bool) or isinstance(b, bool) or not isinstance(a, (int, float)) or not isinstance(b, (int, float)):
            return False
        return a == b or abs(a - b) <= rel * max(abs(a), abs(b))
    return a == b


def shallow_checkout() -> bool:
    """Whether this checkout lacks the repository's history (CI's test jobs fetch one commit): a test of the history
    returns 'skip' there and runs wherever the history is."""
    import subprocess
    root = pathlib.Path(__file__).resolve().parents[4]
    got = subprocess.run(["git", "-C", str(root), "rev-parse", "--is-shallow-repository"], capture_output=True, text=True)
    return got.returncode != 0 or got.stdout.strip() == "true"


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
