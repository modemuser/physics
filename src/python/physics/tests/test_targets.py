"""Test-driven physics (procedure, rule 14, 15 Dec): a target the package does not reach is an expected failure that
states the target (tests/targets.py), never a passing test that asserts the miss.

The guard reads every test module, in two readings. A test_ function without @expected_failure is a miss written as a
pass when
  1. its docstring speaks of a published or measured target AND of a miss (MISS, TARGET); or
  2. it sets the package against a measured value from one of rule 3's data modules (physics.codata,
     particles.measured, atoms.measured, nuclei.measured, spacetime.measured: a difference or quotient with the package
     on one side and only measured values on the other, followed through the module's names and the test's own) and
       - asserts a band on it that leaves out agreement: lo < x < hi leaving out both 0 and 1, x > k or x < -k with
         k > 1, or k M < x < M with M the measured value; or
       - says in its name, docstring or comments that the package is off (OFF: miss, per cent off, sigma low, below
         NIST, too large, a gap ...) and bounds the deviation by a number typed in the test.
The second reading was added after the scoreboard audit (15 Dec) found five misses written as passes that the first
let through; test_the_guard_sees_the_five_of_the_audit keeps them, as they were written, as its fixtures.
Tests written before the rule are listed in OLDER with what they owe; the list only shrinks (an entry that no longer
trips the guard must be removed)."""
from __future__ import annotations

import ast
import pathlib
import re
import sys
from typing import Callable

from physics.tests.targets import run_module

HERE = pathlib.Path(__file__).resolve().parent
MISS = re.compile(r"\bFAILS\b|\bdoes not reach\b|\bdisagree|\bnot the hierarchy\b|\bnothing to match\b|\bnot reached\b"
                  r"|\bmisses\b|\bdoes not match\b|\bis not the measured\b", re.I)
TARGET = re.compile(r"measured|published|target|PDG|CODATA|NIST|IAEA|Planck", re.I)

# written before rule 14 and still owing their split into a passing fact and an expected-failure target; empty since
# run 2607, which split the last six (it only shrinks: a new miss written as a pass fails the guard instead)
OLDER: set[tuple[str, str]] = set()

# The second reading (15 Dec, the scoreboard audit found five misses written as passes that the wording above let
# through): a test that sets the package against a measured value (from one of the data modules, directly or through a
# name built from one) and asserts a band on the deviation that leaves out agreement, or says in its name, docstring or
# comments that it is off and bounds the deviation by a typed number. The data modules, as rule 3 names them:
DATA_MODULES = ("physics.codata", "physics.particles.measured", "physics.atoms.measured", "physics.nuclei.measured",
                "physics.spacetime.measured")
# words of a miss, read in a test's name, docstring and comments, only where the test sets the package against a
# measured value
OFF = re.compile(r"\bmiss(?:es|ed)?\b|\bmean miss\b|per ?cent off|%\s*off|\boff (?:CODATA|PDG|NIST|IAEA|Planck|the measured)"
                 r"|\bsigma (?:low|high)\b|\bσ (?:low|high)\b|\btimes too\b|\btoo (?:large|small|weak|strong|steep)\b"
                 r"|\bbelow (?:NIST|CODATA|PDG|IAEA|Planck|the measured|measured|every measured)\b"
                 r"|\babove (?:NIST|CODATA|PDG|IAEA|Planck|the measured)\b|\bknown gap\b|^test gap\b", re.I)


def _imports(tree: ast.AST) -> tuple[set[str], set[str]]:
    """(names bound to a data module or to a name imported from one, names bound to the rest of the package)"""
    data, package = set(), set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module and n.module.startswith("physics"):
            for a in n.names:
                is_data = n.module in DATA_MODULES or f"{n.module}.{a.name}" in DATA_MODULES
                (data if is_data else package).add(a.asname or a.name)
        elif isinstance(n, ast.Import):
            for a in n.names:
                if a.name.startswith("physics"):
                    (data if a.name in DATA_MODULES else package).add(a.asname or a.name.split(".")[0])
    package.discard("tests")
    return data, package - data


def _reads(node: ast.AST, names: set[str]) -> bool:
    return any(isinstance(n, ast.Name) and n.id in names for n in ast.walk(node))


def _bound(node: ast.AST) -> set[str]:
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}


def _close(pairs: list[tuple[set[str], ast.AST]], names: set[str]) -> set[str]:
    """names, closed under the bindings: a name bound to what reads one of them is one of them"""
    names = set(names)
    grew = True
    while grew:
        grew = False
        for bound, node in pairs:
            if not bound <= names and _reads(node, names):
                names |= bound
                grew = True
    return names


def _assign(targets: list[ast.AST], value: ast.AST) -> list[tuple[set[str], ast.AST]]:
    """a, b = x, y binds a to x and b to y; anything else binds every name of the targets to the whole value"""
    out: list[tuple[set[str], ast.AST]] = []
    for t in targets:
        if isinstance(t, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)) \
                and len(t.elts) == len(value.elts) and not any(isinstance(e, ast.Starred) for e in t.elts):
            for te, ve in zip(t.elts, value.elts):
                out.extend(_assign([te], ve))
        else:
            out.append((_bound(t), value))
    return out


def _top_bindings(tree: ast.Module) -> list[tuple[set[str], ast.AST]]:
    out: list[tuple[set[str], ast.AST]] = []
    for n in tree.body:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and not n.name.startswith("test_"):
            out.append(({n.name}, n))
        elif isinstance(n, ast.Assign):
            out.extend(_assign(n.targets, n.value))
        elif isinstance(n, ast.AnnAssign) and n.value is not None:
            out.append((_bound(n.target), n.value))
    return out


def _local_bindings(fn: ast.FunctionDef) -> list[tuple[set[str], ast.AST]]:
    out: list[tuple[set[str], ast.AST]] = []
    for n in ast.walk(fn):
        if isinstance(n, ast.Assign):
            out.extend(_assign(n.targets, n.value))
        elif isinstance(n, (ast.AnnAssign, ast.AugAssign)) and n.value is not None:
            out.append((_bound(n.target), n.value))
        elif isinstance(n, (ast.For, ast.comprehension)):
            out.append((_bound(n.target), n.iter))
        elif isinstance(n, ast.FunctionDef) and n is not fn:
            out.append(({n.name}, n))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) \
                and n.func.attr in ("append", "extend", "add", "update", "insert"):
            out.append(({n.func.value.id}, n))
    return out


def _deviations(pairs: list[tuple[set[str], ast.AST]], data: set[str], package: set[str],
                seed: set[str] = frozenset()) -> set[str]:
    """names bound to a deviation of the package from a measured value (see _is_deviation), closed under the bindings"""
    out = set(seed)
    grew = True
    while grew:
        grew = False
        for bound, node in pairs:
            if not bound <= out and _is_deviation(node, data, package, out):
                out |= bound
                grew = True
    return out


def _is_deviation(x: ast.AST, data: set[str], package: set[str], deviations: set[str]) -> bool:
    """x holds a difference or quotient of the package's value and a measured one (one side reads the package, the other
    a measured value and nothing of the package), or a name bound to one"""
    for n in ast.walk(x):
        if isinstance(n, ast.Name) and n.id in deviations:
            return True
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Sub, ast.Div)):
            l_p, l_d, r_p, r_d = (_reads(n.left, package), _reads(n.left, data), _reads(n.right, package),
                                  _reads(n.right, data))
            if (l_p and r_d and not r_p) or (r_p and l_d and not l_p):
                return True
    return False


def _number(node: ast.AST) -> float | None:
    """the value of a constant expression of numbers (1.5, -3, 15.0 / 64.0), else None"""
    if not all(isinstance(n, (ast.Constant, ast.UnaryOp, ast.BinOp, ast.operator, ast.unaryop)) for n in ast.walk(node)):
        return None
    try:
        v = eval(compile(ast.Expression(node), "<band>", "eval"), {"__builtins__": {}})
    except Exception:
        return None
    return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else None


def _scaled(x: ast.AST) -> tuple[float, str] | None:
    """c * E or E * c (c a number) as (c, E); E alone as (1, E)"""
    if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Mult):
        for k, e in ((x.left, x.right), (x.right, x.left)):
            if _number(k) is not None and _number(e) is None:
                return _number(k), ast.unparse(e)
    return (1.0, ast.unparse(x)) if _number(x) is None else None


def _band_leaves_out_agreement(c: ast.Compare, compared: Callable[[ast.AST], bool],
                               measured_end: Callable[[ast.AST], bool] = lambda x: False) -> bool:
    """On a deviation of the package from a measured value (`compared`): lo < x < hi with constant ends
    that leave out both 0 (a difference) and 1 (a ratio); or x > k, x < -k with k > 1 (a count of sigmas, a factor);
    or k M < x < M, the ends one measured value M (`measured_end`) scaled, that leaves out x = M.
    Each band asserts the miss."""
    ops, terms = c.ops, [c.left, *c.comparators]
    if len(ops) == 2 and measured_end(terms[0]) and measured_end(terms[2]):
        ends = _scaled(terms[0]), _scaled(terms[2])
        if None not in ends and ends[0][1] == ends[1][1]:
            (lo, _), (hi, _) = ends
            strict = [isinstance(o, (ast.Lt, ast.Gt)) for o in ops]
            if lo > hi:
                lo, hi, strict = hi, lo, strict[::-1]
            return not (lo < 1 < hi or (lo == 1 and not strict[0]) or (hi == 1 and not strict[1]))
    if len(ops) == 2 and (all(isinstance(o, (ast.Lt, ast.LtE)) for o in ops)
                          or all(isinstance(o, (ast.Gt, ast.GtE)) for o in ops)):
        lo, hi = _number(terms[0]), _number(terms[2])
        if lo is None or hi is None or not compared(terms[1]):
            return False
        lo, hi = min(lo, hi), max(lo, hi)
        return not lo <= 0 <= hi and not lo <= 1 <= hi
    if len(ops) == 1:
        op, x, k = ops[0], c.left, _number(c.comparators[0])
        if k is None:
            x, k = c.comparators[0], _number(c.left)
            op = {ast.Lt: ast.Gt, ast.LtE: ast.GtE, ast.Gt: ast.Lt, ast.GtE: ast.LtE}.get(type(op), type(op))()
        if k is None or not compared(x):
            return False
        return (isinstance(op, (ast.Gt, ast.GtE)) and k > 1) or (isinstance(op, (ast.Lt, ast.LtE)) and k < -1)
    return False


def _bounded_by_a_typed_number(c: ast.Compare, compared: Callable[[ast.AST], bool], named: set[str]) -> bool:
    """a deviation (`compared`) or a measured end set against a bound that reads nothing of the package or the data:
    a number typed in the test (the band of a miss, when the test's words say it is off)"""
    terms = [c.left, *c.comparators]
    return any(compared(t) for t in terms) and any(not _reads(t, named) and not compared(t) for t in terms)


def _comments(source: str, fn: ast.FunctionDef) -> str:
    lines = source.splitlines()[fn.lineno - 1:fn.end_lineno]
    return " ".join(line.split("#", 1)[1] for line in lines if "#" in line)


def misses_written_as_passes(source: str) -> list[str]:
    """names of test_ functions in `source`, carrying no expected-failure mark, that either speak of a target and a miss
    in their docstring (the first reading), or set the package against a measured value from one of rule 3's data
    modules and assert a band that leaves out agreement, or say in their name, docstring or comments that the package
    is off (the second reading, 15 Dec)"""
    tree = ast.parse(source)
    data, package = _imports(tree)
    top = _top_bindings(tree)
    data, package = _close(top, data), _close(top, package)
    top_dev = _deviations(top, data, package)
    out = []
    for n in tree.body:
        if not (isinstance(n, ast.FunctionDef) and n.name.startswith("test_")):
            continue
        if any("expected_failure" in ast.unparse(d) for d in n.decorator_list):
            continue
        doc = ast.get_docstring(n) or ""
        if MISS.search(doc) and TARGET.search(doc):
            out.append(n.name)
            continue
        local = _local_bindings(n)
        d, p = _close(local, data), _close(local, package)
        dev = _deviations(local, d, p, top_dev)

        def compared(x: ast.AST, d: set[str] = d, p: set[str] = p, dev: set[str] = dev) -> bool:
            return _is_deviation(x, d, p, dev)

        def measured_end(x: ast.AST, d: set[str] = d, p: set[str] = p) -> bool:
            return _reads(x, d) and not _reads(x, p)

        if not (compared(n) or any(isinstance(c, ast.Compare) and len(c.ops) == 2 and measured_end(c.left)
                                   and measured_end(c.comparators[1]) and _reads(c.comparators[0], p)
                                   for c in ast.walk(n))):
            continue
        compares = [c for a in ast.walk(n) if isinstance(a, ast.Assert) for c in ast.walk(a.test)
                    if isinstance(c, ast.Compare)]
        banded = any(_band_leaves_out_agreement(c, compared, measured_end) for c in compares)
        typed = any(_bounded_by_a_typed_number(c, compared, d | p) for c in compares)
        said = OFF.search(" ".join((n.name.replace("_", " "), doc, _comments(source, n))))
        if banded or (said and typed):
            out.append(n.name)
    return out


def test_the_guard_sees_a_miss_written_as_a_pass() -> None:
    bad = 'def test_x():\n    """The measured masses: the split is not the hierarchy."""\n'
    good = ('@expected_failure("two and one only")\ndef test_x():\n    """Target (PDG): the measured masses come out."""\n'
            'def test_y():\n    """The package\'s split is (9 phi + 8)/5 (a fact)."""\n')
    assert misses_written_as_passes(bad) == ["test_x"]
    assert misses_written_as_passes(good) == []


# The five the scoreboard audit found (15 Dec), cut down to their imports and the asserts that pinned the miss, as they
# stood before their split; and tests that assert agreement, which the guard must leave alone.
AUDIT_FIVE = {
    "test_layers_sheet": '''
from fractions import Fraction
from physics import codata
from physics.modem import projection
def test_rates_and_couplings_through_the_six_layers() -> None:
    """comparing sin^2 theta_W = 15/64 against CODATA weak mixing angle"""
    s2w_codata, s2w_sig, _ = codata.value("weak mixing angle")
    s2w_hinge = float(projection.weak_mixing(Fraction(-1, 4)))
    miss_codata = (s2w_hinge - s2w_codata) / s2w_codata
    assert 0.050 < miss_codata < 0.052      # +5.08% vs CODATA on-shell
    assert (s2w_hinge - s2w_codata) / s2w_sig > 40.0
''',
    "spacetime/test_cosmos": '''
from fractions import Fraction
from physics import codata
from physics.modem import projection as P
from physics.spacetime import cosmos, measured as C
def test_the_hubble_constant_from_1920() -> None:
    """with the machine's 2^-127 H0 = 66.99, 1.6 sigma low"""
    G, mp, c = (codata.value(q)[0] for q in ("G", "m_p", "c"))
    H, s, _ = C.table2("H0")
    h_machine = cosmos.hubble(P.gravitational_coupling(Fraction(-1, 4)), G, mp, c)
    assert abs(h_machine - 66.99) < 0.01 and 1.5 < (H - h_machine) / s < 1.7
''',
    "particles/test_anomalous_moment": '''
from physics import codata
from physics.particles import anomalous_moment as A
def test_against_schwinger_a_miss_by_ten() -> None:
    """a_e comes out 9.52 to 10.05 times the measured anomaly"""
    alpha = codata.value("fine-structure constant")[0]
    a_e = codata.value("electron mag. mom. anomaly")[0]
    ratios = [A.anomaly(alpha, s) / a_e for s in A.series()]
    assert all(9.52 < r < 10.06 for r in ratios)
''',
    "atoms/test_field": '''
def test_first_ionization_takes_the_p_electron() -> None:
    """Hartree-Fock below NIST (atoms.measured) and within 15 per cent of it for each"""
    from physics.atoms import measured
    from physics.atoms.field import hartree_fock as X
    ie = measured.ionization_energies(0)
    for z in range(5, 11):
        hf, nist = X.first_ionization(z), ie[z][1].x
        assert 0.85 * nist < hf < nist, (z, hf, nist)
''',
    "nuclei/test_chart": '''
import numpy as np
from physics.nuclei import chart as nu
from physics.nuclei.measured import ground_states
M = dict(ground_states())
MISS = {k: nu.binding(*k) - M[k] for k in M}
def mean_miss() -> float:
    return float(np.mean([abs(v) for v in MISS.values()]))
def test_whole_table_mean_miss():
    assert len(M) == 2540
    assert mean_miss() < 1.85, mean_miss()                                 # 1.84 MeV over 2540 measured nuclides
''',
}

AGREEMENTS = '''
from physics import codata
from physics.atoms import measured
from physics.modem import lens, projection
from physics.spacetime import cosmos, measured as C
def test_a_difference_within_the_error() -> None:
    """The package's value meets CODATA's within its error."""
    v, s, _ = codata.value("weak mixing angle")
    assert abs(projection.weak_mixing(0) - v) <= s
def test_a_ratio_band_round_one() -> None:
    """Within a per mille of NIST."""
    assert 0.999 < lens.seen_binding(1, 2) / measured.ionization_energies(0)[1][1].x < 1.001
def test_the_data_alone() -> None:
    """A fact of the measured table: the masses lie in their band (no package value in it)."""
    H, s, _ = C.table2("H0")
    assert 60 < H < 70 and (H - 67) / s > 1.5
def test_a_package_value_with_measured_inputs() -> None:
    """The machine's H0 from 1920: 66.99 km/s/Mpc, a fact of the package."""
    G = codata.value("G")[0]
    assert 66.98 < cosmos.hubble(2.0 ** -127, G) < 67.0
'''


def test_the_guard_sees_the_five_of_the_audit() -> None:
    """The five misses written as passes the scoreboard audit found (15 Dec), as they were written, trip the guard; tests
    that assert agreement, or a band on measured data alone, or on a package value with measured inputs, do not."""
    for name, source in AUDIT_FIVE.items():
        assert misses_written_as_passes(source), name
    assert misses_written_as_passes(AGREEMENTS) == []


def test_no_target_miss_is_written_as_a_pass() -> None:
    found = set()
    for f in sorted(HERE.rglob("test_*.py")):
        if f.name == "test_targets.py":
            continue
        found |= {(str(f.relative_to(HERE)), name) for name in misses_written_as_passes(f.read_text())}
    new = sorted(found - OLDER)
    assert new == [], f"a target miss written as a passing test (rule 14: make it @expected_failure): {new}"
    stale = sorted(OLDER - found)
    assert stale == [], f"remove from OLDER, no longer a miss written as a pass: {stale}"


def test_the_method_is_named_everywhere() -> None:
    """The method's name stands in every document of the method: METHOD, CONTRIBUTING, README, AGENTS."""
    root = HERE.parents[3]
    for name in ("METHOD.md", "CONTRIBUTING.md", "README.md", "AGENTS.md"):
        text = (root / name).read_text()
        assert "test-driven physics" in text.lower(), name
        assert "expected failure" in text.lower(), name


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
