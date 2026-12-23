"""Test-driven physics (procedure, rule 14, 15 Dec): a target the package does not reach is an expected failure that
states the target (tests/targets.py), never a passing test that asserts the miss.

The guard reads every test module, in five readings. A test_ function without @expected_failure is a miss written as a
pass when
  1. its docstring speaks of a published or measured target AND of a miss (MISS, TARGET); or
  2. it sets the package against a measured value from one of rule 3's data modules (physics.data.codata,
     data.pdg, data.nist, data.iaea, data.planck: a difference or quotient with the package
     on one side and only measured values on the other, followed through the module's names and the test's own, or a
     helper that sets the package's formula against the same formula fed the measured table) and
       - asserts a band on it that leaves out agreement: lo < x < hi leaving out both 0 and 1, x > k or x < -k with
         k > 1, or k M < x < M with M the measured value; or
       - says in its name, docstring or comments that the package is off (OFF: miss, per cent off, sigma low, below
         NIST, too large, a gap ...) and bounds the deviation by a number typed in the test; or
  3. it reads the package and a measured value, says miss (in its words, or by reading a name called a miss:
     MISS, mean_miss), and holds a deviation of the package from the measured value under a typed ceiling above
     numerical exactness (EXACT): |MISS| < 1.5 MeV, a mean miss < 0.011 a nucleon; or
  4. it asserts a band pinned round a miss (a row's `pinned`); or
  5. its name or docstring says a miss in so many words (SAID: miss, missed, misses, n errors off, off by, smaller,
     larger, below or above every measured) and it reads a measured value: a name from a data module (followed through
     the module's bindings and the test's own), a name from a package module that itself imports a data module
     (observer.particles.mixing's ckm_measured, pmns_pulls ...), or a call whose name says measured; or
  6. its name or docstring says a miss (SAID) and it calls a function of the package that reads a measured value
     itself or through the functions it calls, followed up to DEPTH calls deep across the package's modules
     (hand_pairing.quark_verdict -> compare -> quark_angle.triple, which reads data.pdg; hydrogen's
     scale_ratio_audit, which reads CODATA's alpha and m_p/m_e through config); physics.config is followed only into a
     setting whose value reads a data module (config.get("alpha_em") reads CODATA, config.get("turn") reads nothing
     measured).
And no module of the package pins a band round a miss (a name or keyword of a miss bound to two typed numbers, as
pdg_views' miss_tol was): a target the package does not reach is a target row, its agreement an expected failure.
The second reading was added after the scoreboard audit (15 Dec) found five misses written as passes that the first
let through; test_the_guard_sees_the_five_of_the_audit keeps them, as they were written, as its fixtures. The third
and fourth readings and the package's pins were added the same day for six that the second let through (five in the
nuclear chart, the pdg_views rows 'off on purpose'); test_the_guard_sees_the_ceilings_and_the_pins keeps them. The
fifth reading was added the same day for four that the others let through (test_the_ckm_is_missed twice,
test_the_pmns_is_missed, test_the_modems_family_splits_are_smaller_than_every_measured_step): their measured values
came through a package module, not a data module's import, and their comparisons were no deviation bounded away from
agreement; test_the_guard_sees_a_miss_said_in_words keeps them. The sixth reading was added the same day for three that
the fifth let through (hand_pairing's test_quark_rule_misses, test_hydrogen's scale-ratio audit twice): their test
module binds a package module that does not import a data module itself, the measured value is read two or three calls
down. Following the imports of whole modules two levels down instead would also trip facts whose words say miss and
that read no measured value (hand_pairing's lepton_rules_tried, walk_spin's year_amplitude); following the calls does
not. test_the_guard_follows_the_calls keeps them.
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
DATA_MODULES = ("physics.data.codata", "physics.data.codata_transitions", "physics.data.pdg", "physics.data.nist",
                "physics.data.iaea", "physics.data.planck", "physics.data.gwtc", "physics.data.gpb",
                "physics.data.nicer", "physics.data.hst", "physics.data.nanograv", "physics.data.gw170817",
                "physics.data.sgr1806", "physics.data.clocks", "physics.data.pdg_r_ratio", "physics.data.pdg_mc",
                "physics.data.bgs2005", "physics.data.ccfr1998",
                "physics.data.ruester2006", "physics.data.bps1971", "physics.data.apr1998",
                "physics.data.fields2020_bbn", "physics.data.white_dwarfs", "physics.data.bedard2020",
                "physics.data.solids", "physics.data.superconductor_gaps",
                "physics.data.hydrogen_molecule", "physics.data.hf_limits", "physics.data.bethe_logs",
                "physics.data.baiko2001", "physics.data.quark_masses")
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
    if isinstance(x, ast.FunctionDef) and _fed_the_measured(x, data, package):
        return True
    for n in ast.walk(x):
        if isinstance(n, ast.Name) and n.id in deviations:
            return True
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Sub, ast.Div)):
            l_p, l_d, r_p, r_d = (_reads(n.left, package), _reads(n.left, data), _reads(n.right, package),
                                  _reads(n.right, data))
            if (l_p and r_d and not r_p) or (r_p and l_d and not l_p):
                return True
    return False


def _fed_the_measured(fn: ast.FunctionDef, data: set[str], package: set[str]) -> bool:
    """a helper that sets the package's formula against the same formula fed the measured table: inside fn, a function
    of its own that reads only measured values (def _m(z, n): return M[(z, n)]) is passed to the package
    (released(way, *k, B=_m)), and a difference or quotient sets what reads it against what reads the package alone"""
    local = _local_bindings(fn)
    table = {next(iter(b)) for b, node in local if isinstance(node, (ast.FunctionDef, ast.Lambda)) and len(b) == 1
             and _reads(node, data) and not _reads(node, package)}
    if not table:
        return False
    fed, package = _close(local, table), _close(local, package)
    for n in ast.walk(fn):
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Sub, ast.Div)):
            for a, b in ((n.left, n.right), (n.right, n.left)):
                if _reads(a, fed) and _reads(b, package) and not _reads(b, fed):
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


# The third reading (15 Dec, after the second): a miss written as a ceiling. A test that reads both the package and a
# measured value, says it is a miss (OFF in its name, docstring or comments, or a name it reads that is called a miss:
# MISS, mean_miss), and holds a deviation of the package from the measured value (or a name called a miss) under a
# typed number above numerical exactness (|MISS| < 1.5 MeV, mean < 0.011, got[1] <= mev) asserts the size of a miss:
# agreement is within the measured value's error, never under a typed ceiling. A ceiling at or below EXACT (abs(MISS[helium-4]) < 1e-9) is agreement to the digits and stays a pass.
EXACT = 1e-6
NAMED_MISS = re.compile(r"miss", re.I)


def _typed_value(x: ast.AST, local: list[tuple[set[str], ast.AST]]) -> float | None:
    """the value of a typed bound: a constant expression, or a name the test binds to one; None when typed but not
    read here (a name bound by a loop over a typed table)"""
    v = _number(x)
    if v is None and isinstance(x, ast.Name):
        for bound, node in local:
            if bound == {x.id}:
                v = _number(node)
    return v


def _ceiling_on_a_miss(source: str, fn: ast.FunctionDef, local: list[tuple[set[str], ast.AST]], d: set[str],
                       p: set[str], dev: set[str]) -> bool:
    """the third reading: fn reads the package and a measured value, says miss, and asserts a typed ceiling above
    EXACT on what it reads"""
    if not (_reads(fn, d) and _reads(fn, p)):
        return False
    named = _close(local, {x.id for x in ast.walk(fn) if isinstance(x, ast.Name) and NAMED_MISS.search(x.id)
                           and x.id in d | p | dev})
    words = " ".join((fn.name.replace("_", " "), ast.get_docstring(fn) or "", _comments(source, fn)))
    if not (OFF.search(words) or named):
        return False
    missed = dev | named
    for a in ast.walk(fn):
        if not isinstance(a, ast.Assert):
            continue
        for c in ast.walk(a.test):
            if not isinstance(c, ast.Compare):
                continue
            terms = [c.left, *c.comparators]
            for i, op in enumerate(c.ops):
                below, above = (terms[i], terms[i + 1]) if isinstance(op, (ast.Lt, ast.LtE)) else \
                    (terms[i + 1], terms[i]) if isinstance(op, (ast.Gt, ast.GtE)) else (None, None)
                if below is None or not _reads(below, missed) or _reads(above, d | p | dev):
                    continue
                v = _typed_value(above, local)
                if v is None or v > EXACT:
                    return True
    return False


# A miss pinned in the package itself (15 Dec): a band of two typed numbers given to a name that speaks of a miss
# (pdg_views' off(..., miss_tol=(0.012, 0.013))), the package's verdict that the miss stays in it (a row's `pinned`),
# and a test that asserts that verdict. Agreement is a tolerance round the measured value, never a band round a miss.
PINNED = re.compile(r"^pinned$|miss_?(?:tol|band|range)", re.I)


def _band(x: ast.AST) -> bool:
    return isinstance(x, (ast.Tuple, ast.List)) and len(x.elts) == 2 and all(_number(e) is not None for e in x.elts)


def misses_pinned_in_the_package(source: str) -> list[str]:
    """the places in a package module (not a test) where a band of typed numbers is set round a miss: a keyword or a
    name that speaks of a miss bound to two numbers, as 'line: name=(lo, hi)'"""
    out = []
    for n in ast.walk(ast.parse(source)):
        if isinstance(n, ast.keyword) and n.arg and NAMED_MISS.search(n.arg) and _band(n.value):
            out.append(f"{n.value.lineno}: {n.arg}={ast.unparse(n.value)}")
        elif isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None and _band(n.value):
            for t in (n.targets if isinstance(n, ast.Assign) else [n.target]):
                if isinstance(t, ast.Name) and NAMED_MISS.search(t.id):
                    out.append(f"{n.lineno}: {t.id}={ast.unparse(n.value)}")
    return out


# The fifth reading (15 Dec, after the fourth): a miss said in so many words. The four readings above let through
# test_mixing's test_the_ckm_is_missed and test_the_pmns_is_missed and test_mixing_broken's test_the_ckm_is_missed,
# whose measured values come through the package (mixing.ckm_measured, measured_wolfenstein, pmns_pulls), so no data
# module is imported in the test and no deviation is seen; and test_families_from_the_side's
# test_the_modems_family_splits_are_smaller_than_every_measured_step, which imports data.pdg but sets the
# measured steps against the package's largest split by a plain comparison (x > top), no difference or quotient, and
# whose words ('smaller than every measured') OFF did not know. A test whose name or docstring says a miss and that
# reads a measured value by any road asserts the miss.
SAID = re.compile(r"\bmiss(?:es|ed)?\b|\b(?:errors?|sigmas?|σ|per ?cent|%)\s+off\b"
                  r"|\boff (?:by|the measured|CODATA|PDG|NIST|IAEA|Planck)\b"
                  r"|\b(?:smaller|larger|less|more) than every measured\b|\b(?:below|above) every measured\b", re.I)
MEASURED_NAME = re.compile(r"measured", re.I)
PACKAGE = HERE.parent


def _module_file(module: str) -> pathlib.Path | None:
    """the file of a dotted module of the package (physics.observer.particles.mixing), or None"""
    if not module.startswith("physics.") or module.startswith("physics.tests"):
        return None
    base = PACKAGE.joinpath(*module.split(".")[1:])
    for f in (base.with_suffix(".py"), base / "__init__.py"):
        if f.exists():
            return f
    return None


_IMPORTS_DATA: dict[str, bool] = {}


def _imports_data(module: str) -> bool:
    """a module of the package (not a data module itself) that imports one of the data modules"""
    if module not in _IMPORTS_DATA:
        f = _module_file(module)
        _IMPORTS_DATA[module] = f is not None and module not in DATA_MODULES and bool(_imports(ast.parse(f.read_text()))[0])
    return _IMPORTS_DATA[module]


def _near_the_data(tree: ast.AST) -> set[str]:
    """names a test module binds to a package module that imports a data module, or imports from one"""
    out = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module and n.module.startswith("physics"):
            if n.module in DATA_MODULES:
                continue
            for a in n.names:
                full = f"{n.module}.{a.name}"
                if full not in DATA_MODULES and (_imports_data(full) or _imports_data(n.module)):
                    out.add(a.asname or a.name)
        elif isinstance(n, ast.Import):
            for a in n.names:
                if _imports_data(a.name):
                    out.add(a.asname or a.name.split(".")[0])
    return out


def _says_a_miss_and_reads_the_measured(fn: ast.FunctionDef, measured: set[str]) -> bool:
    """the fifth reading: fn's name or docstring says a miss (SAID) and fn reads a measured value (a name of `measured`,
    or a call whose name says measured)"""
    if not SAID.search(" ".join((fn.name.replace("_", " "), ast.get_docstring(fn) or ""))):
        return False
    for x in ast.walk(fn):
        if isinstance(x, ast.Name) and x.id in measured:
            return True
        if isinstance(x, ast.Call):
            f = x.func
            name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else ""
            if MEASURED_NAME.search(name):
                return True
    return False


# The sixth reading (15 Dec, after the fifth): a miss said in words on a test that reads a measured value through the
# calls of the package. A function of the package reads a measured value when its body reads a name its module binds to
# a data module (or to a name of one), or calls a function of the package that does, DEPTH calls deep at most.
DEPTH = 3
NOT_FOLLOWED = ("physics.config",)
CONFIG = "physics.config"


def _measured_settings() -> frozenset[str]:
    """the names of config's settings whose value reads a data module (through config's own readers, _codata, _iaea
    ...): config.get of one of them reads a measured value; config's other settings are put-ins and numerics"""
    if "" not in _SETTINGS:
        f = _module_file(CONFIG)
        tree = ast.parse(f.read_text()) if f is not None else ast.Module(body=[], type_ignores=[])
        data, _ = _imports(tree)
        readers = {n.name for n in tree.body if isinstance(n, ast.FunctionDef) and _reads(n, data)}
        names = set()
        for c in ast.walk(tree):
            if isinstance(c, ast.Call) and isinstance(c.func, ast.Name) and c.func.id == "Setting":
                kw = {k.arg: k.value for k in c.keywords}
                if isinstance(kw.get("name"), ast.Constant) and "value" in kw and _reads(kw["value"], readers | data):
                    names.add(kw["name"].value)
        _SETTINGS[""] = frozenset(names)
    return _SETTINGS[""]


_SETTINGS: dict[str, frozenset[str]] = {}


def _reads_a_measured_setting(x: ast.AST, links: dict[str, tuple[str, str | None]]) -> bool:
    """x is config.get("<name>") (or get imported from config) of a setting whose value reads a data module"""
    if not (isinstance(x, ast.Call) and x.args and isinstance(x.args[0], ast.Constant)
            and x.args[0].value in _measured_settings()):
        return False
    f = x.func
    if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.attr == "get":
        return links.get(f.value.id) == (CONFIG, None)
    return isinstance(f, ast.Name) and links.get(f.id) == (CONFIG, "get")


def _parsed(module: str) -> tuple[set[str], dict[str, tuple[str, str | None]], dict[str, ast.AST]] | None:
    """(names bound to the data, names bound to the package as (module, name or None for the module itself), the
    module's own functions) of a module of the package, or None for a data module, a test or what is not followed"""
    if module in _PARSED:
        return _PARSED[module]
    f = _module_file(module)
    out = None
    if f is not None and module not in DATA_MODULES and module not in NOT_FOLLOWED:
        tree = ast.parse(f.read_text())
        data, _ = _imports(tree)
        out = (_close(_top_bindings(tree), data), _package_links(tree, module),
               {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)})
    _PARSED[module] = out
    return out


_PARSED: dict[str, tuple[set[str], dict[str, tuple[str, str | None]], dict[str, ast.AST]] | None] = {}


def _package_links(tree: ast.AST, here: str = "") -> dict[str, tuple[str, str | None]]:
    """names a module binds to a module of the package (module, None) or to a name imported from one (module, name)"""
    out: dict[str, tuple[str, str | None]] = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module and n.module.startswith("physics") \
                and not n.module.startswith("physics.tests"):
            for a in n.names:
                full = f"{n.module}.{a.name}"
                out[a.asname or a.name] = (full, None) if _module_file(full) is not None else (n.module, a.name)
        elif isinstance(n, ast.Import):
            for a in n.names:
                if a.name.startswith("physics.") and a.asname:
                    out[a.asname] = (a.name, None)
    return out


_READS_MEASURED: dict[tuple[str, str, int], bool] = {}


def _function_reads_measured(module: str, name: str, depth: int = DEPTH) -> bool:
    """the function `name` of a package module reads a measured value, itself or through the package functions it
    calls, at most `depth` calls deep"""
    key = (module, name, depth)
    if key in _READS_MEASURED:
        return _READS_MEASURED[key]
    _READS_MEASURED[key] = False                       # a call back into itself reads nothing new
    parsed = _parsed(module) if depth > 0 else None
    found = False
    if parsed is not None and name in parsed[2]:
        data, links, own = parsed
        fn = own[name]
        found = _reads(fn, data) or any(_call_reads_measured(module, x, links, own, depth - 1) for x in ast.walk(fn))
    _READS_MEASURED[key] = found
    return found


def _call_reads_measured(module: str, x: ast.AST, links: dict[str, tuple[str, str | None]], own: dict[str, ast.AST],
                         depth: int) -> bool:
    """x names a package function (its module's own, a name imported from another, or module.attr) that reads a
    measured value within `depth` calls"""
    if _reads_a_measured_setting(x, links):
        return True
    if isinstance(x, ast.Name):
        if x.id in own:
            return _function_reads_measured(module, x.id, depth)
        target = links.get(x.id)
        return target is not None and target[1] is not None and _function_reads_measured(target[0], target[1], depth)
    if isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name):
        target = links.get(x.value.id)
        return target is not None and target[1] is None and _function_reads_measured(target[0], x.attr, depth)
    return False


def _says_a_miss_and_calls_the_measured(fn: ast.FunctionDef, links: dict[str, tuple[str, str | None]]) -> bool:
    """the sixth reading: fn's name or docstring says a miss (SAID) and fn calls a package function that reads a
    measured value within DEPTH calls"""
    if not SAID.search(" ".join((fn.name.replace("_", " "), ast.get_docstring(fn) or ""))):
        return False
    return any(_call_reads_measured("", x, links, {}, DEPTH) for x in ast.walk(fn))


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
    near = _close(top, _near_the_data(tree))
    links = _package_links(tree)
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
        if any(isinstance(x, ast.Attribute) and PINNED.search(x.attr) for a in ast.walk(n) if isinstance(a, ast.Assert)
               for x in ast.walk(a.test)):
            out.append(n.name)
            continue
        local = _local_bindings(n)
        d, p = _close(local, data), _close(local, package)
        dev = _deviations(local, d, p, top_dev)
        if _ceiling_on_a_miss(source, n, local, d, p, dev):
            out.append(n.name)
            continue
        if _says_a_miss_and_reads_the_measured(n, d | _close(local, near)) or _says_a_miss_and_calls_the_measured(n, links):
            out.append(n.name)
            continue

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
from physics.data import codata
from physics.modem import projection
def test_rates_and_couplings_through_the_six_layers() -> None:
    """comparing sin^2 theta_W = 15/64 against CODATA weak mixing angle"""
    s2w_codata, s2w_sig, _ = codata.value("weak mixing angle")
    s2w_hinge = float(projection.weak_mixing(Fraction(-1, 4)))
    miss_codata = (s2w_hinge - s2w_codata) / s2w_codata
    assert 0.050 < miss_codata < 0.052      # +5.08% vs CODATA on-shell
    assert (s2w_hinge - s2w_codata) / s2w_sig > 40.0
''',
    "observer/test_cosmos": '''
from fractions import Fraction
from physics.data import codata
from physics.modem import projection as P
from physics.observer import cosmos
from physics.data import planck as C
def test_the_hubble_constant_from_1920() -> None:
    """with the machine's 2^-127 H0 = 66.99, 1.6 sigma low"""
    G, mp, c = (codata.value(q)[0] for q in ("G", "m_p", "c"))
    H, s, _ = C.table2("H0")
    h_machine = cosmos.hubble(P.gravitational_coupling(Fraction(-1, 4)), G, mp, c)
    assert abs(h_machine - 66.99) < 0.01 and 1.5 < (H - h_machine) / s < 1.7
''',
    "observer/particles/test_anomalous_moment": '''
from physics.data import codata
from physics.observer.particles import anomalous_moment as A
def test_against_schwinger_a_miss_by_ten() -> None:
    """a_e comes out 9.52 to 10.05 times the measured anomaly"""
    alpha = codata.value("fine-structure constant")[0]
    a_e = codata.value("electron mag. mom. anomaly")[0]
    ratios = [A.anomaly(alpha, s) / a_e for s in A.series()]
    assert all(9.52 < r < 10.06 for r in ratios)
''',
    "observer/atoms/field/test_field": '''
def test_first_ionization_takes_the_p_electron() -> None:
    """Hartree-Fock below NIST (data.nist) and within 15 per cent of it for each"""
    from physics.data import nist
    from physics.observer.atoms.field import hartree_fock as X
    ie = nist.ionization_energies(0)
    for z in range(5, 11):
        hf, nist = X.first_ionization(z), ie[z][1].x
        assert 0.85 * nist < hf < nist, (z, hf, nist)
''',
    "observer/nuclei/test_chart": '''
import numpy as np
from physics.observer.nuclei import chart as nu
from physics.data.iaea import ground_states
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
from physics.data import codata
from physics.data import nist
from physics.modem.projection import lens
from physics.modem import projection
from physics.observer import cosmos
from physics.data import planck as C
def test_a_difference_within_the_error() -> None:
    """The package's value meets CODATA's within its error."""
    v, s, _ = codata.value("weak mixing angle")
    assert abs(projection.weak_mixing(0) - v) <= s
def test_a_ratio_band_round_one() -> None:
    """Within a per mille of NIST."""
    assert 0.999 < lens.seen_binding(1, 2) / nist.ionization_energies(0)[1][1].x < 1.001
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


# The ones the guard's third reading and the pinned bands found (15 Dec, the second audit), cut down to what held the
# miss, as they stood before their split; and agreements beside them the guard must leave alone.
CEILINGS_AND_PINS = {
    "observer/nuclei/test_chart": '''
import numpy as np
from physics.observer.nuclei import chart as nu
from physics.data.iaea import ground_states
M = dict(ground_states())
MISS = {k: nu.binding(*k) - M[k] for k in M}
def mean_miss(sel=lambda Z, N: True) -> float:
    return float(np.mean([abs(v) for k, v in MISS.items() if sel(*k)]))
def released(way, Z, N, B=None):
    B_fn = B or nu.binding
    return B_fn(Z - 1, N) - B_fn(Z, N)
def yes_no(way):
    ks = [k for k in M if (k[0] - 1, k[1]) in M]
    def _m(z, n):
        return M[(z, n)]
    meas = np.array([released(way, *k, B=_m) for k in ks])
    form = np.array([released(way, *k) for k in ks])
    return float(((meas > 0) == (form > 0)).mean()), float(np.abs(form - meas).mean()), len(ks)
def test_per_nucleon_above_100():
    m = float(np.mean([abs(v) / (k[0] + k[1]) for k, v in MISS.items() if k[0] + k[1] >= 100]))
    assert m < 0.011, m                                                    # one part in 800 of 8 MeV a nucleon
def test_some_nuclei_by_name():
    for name, Z, N, within in (('calcium-40', 20, 20, 1.5), ('lead-208', 82, 126, 1.0)):
        assert abs(MISS[(Z, N)]) < within, (name, MISS[(Z, N)])
def test_parity_needs_nothing_more():
    for pz, pn in ((0, 0), (0, 1), (1, 0), (1, 1)):
        m = float(np.mean([v for k, v in MISS.items() if k[0] % 2 == pz and k[1] % 2 == pn and k[0] + k[1] >= 16]))
        assert abs(m) < 0.4, (pz, pn, m)
def test_no_nucleon_held_at_a_loss():
    """The rule closes what was the largest gap: the very neutron-rich light nuclei."""
    for name, Z, N, within in (('boron-21', 5, 16, 2.0), ('helium-10', 2, 8, 2.0)):
        assert abs(MISS[(Z, N)]) < within, (name, MISS[(Z, N)])
    assert mean_miss(lambda Z, N: Z + N < 16) < 1.7, mean_miss(lambda Z, N: Z + N < 16)      # 1.63; was 4.67
def test_every_way_out_yes_or_no():
    """Does the way out release energy? Share of nuclides where formula and measurement agree, and the energy's mean miss."""
    floors = {'neutron out': (0.988, 0.60), 'proton out': (0.984, 0.67)}
    for way, (share, mev) in floors.items():
        got = yes_no(way)
        assert got[0] >= share and got[1] <= mev, (way, got)
''',
    "observer/particles/test_pdg_views": '''
from physics.observer.particles import pdg_views as V
def test_every_row_holds_its_tolerance_or_is_off_on_purpose() -> None:
    for r in V.rows():
        if r.off:
            assert r.pinned is not False, r
''',
    "modem/translation/test_unification": '''
from physics.observer.particles import pdg_views
def test_owed_the_proton_outlives_the_measured_limit() -> None:
    x12 = pdg_views.row("proton_lifetime_x12")
    assert x12.off and x12.pinned, x12.miss
''',
}

PINNED_IN_THE_PACKAGE = '''
COMPARISONS = (
    Comparison("sin2_theta_eff", unification.hinge_weak_angle, ("S044SEF",),
               off("15/64 against the effective angle at the Z", miss_tol=(0.012, 0.013))),
)
MISS_BAND = (6, 8)
'''

LEFT_ALONE = '''
import numpy as np
from physics.observer.nuclei import chart as nu
from physics.data.iaea import ground_states
from physics.data import pdg as PM
from physics.observer.particles import pdg_views as V
M = dict(ground_states())
MISS = {k: nu.binding(*k) - M[k] for k in M}
def refit(build, sel=lambda Z, N: True):
    ks = [k for k in M if sel(*k)]
    rows = [build(*k) for k in ks]
    fixed = np.array([r[0] for r in rows])
    X = np.array([r[1:] for r in rows])
    y = np.array([M[k] for k in ks])
    c = np.linalg.lstsq(X, y - fixed, rcond=None)[0]
    return float(np.mean(np.abs(fixed + X @ c - y))), c
def test_helium_4_is_exact():
    assert abs(MISS[(2, 2)]) < 1e-9
def test_the_fitted_numbers_are_the_fit():
    _miss, (pair, unit) = refit(nu.columns)
    assert abs(pair - nu._chart("chart_pair")) < 0.002
def test_the_package_bindings_of_named_nuclides():
    """The formula's binding of lead-208 (a fact of the package)."""
    assert abs(nu.binding(82, 126) - 1636.5325) < 1e-3
def test_the_mass_ratio_within_its_error():
    """The package's ratio meets the PDG's within its error."""
    r = V.row("muon_electron_ratio")
    assert abs(r.predicted - PM.mass("S004").value / PM.mass("S003").value) <= r.error
def test_the_share_of_agreement_holds():
    hit = sum(1 for k in M if (nu.binding(*k) > 0) == (M[k] > 0))
    assert hit >= 2500
'''

AGREEMENT_IN_THE_PACKAGE = '''
COMPARISONS = (
    Comparison("koide_Q", lambda: 2 / 3, ("S003M",), rel(rel_tol=1e-5)),
    Comparison("top_charge", lambda: 2 / 3, ("Q007TQ",), sigma(1)),
)
BAND = (0.999, 1.001)
'''


def test_the_guard_sees_the_ceilings_and_the_pins() -> None:
    """The misses the guard's third reading and the pinned bands found (15 Dec), as they were written, trip the guard:
    a typed ceiling on a miss (per nucleon, by name, by parity, the light nuclides, the ways out's MeV) and a band
    pinned round a miss in the package and asserted by a test. Agreement to the digits, a fit's own numbers, the
    package's numbers, a comparison within the measured error, a share of agreement, and tolerances round agreement in
    the package do not."""
    assert misses_written_as_passes(CEILINGS_AND_PINS["observer/nuclei/test_chart"]) == [
        "test_per_nucleon_above_100", "test_some_nuclei_by_name", "test_parity_needs_nothing_more",
        "test_no_nucleon_held_at_a_loss", "test_every_way_out_yes_or_no"]
    for name in ("observer/particles/test_pdg_views", "modem/translation/test_unification"):
        assert misses_written_as_passes(CEILINGS_AND_PINS[name]), name
    assert sorted(x.split(": ")[1] for x in misses_pinned_in_the_package(PINNED_IN_THE_PACKAGE)) == [
        "MISS_BAND=(6, 8)", "miss_tol=(0.012, 0.013)"]
    assert misses_written_as_passes(LEFT_ALONE) == []
    assert misses_pinned_in_the_package(AGREEMENT_IN_THE_PACKAGE) == []


# The four the fifth reading was added for (15 Dec), cut down to their imports and what held the miss, as they stood
# before their split; and tests beside them the guard must leave alone.
SAID_IN_WORDS = {
    "observer/particles/test_mixing": '''
import math
from physics.observer.particles import mixing as X
def test_the_ckm_is_missed() -> None:
    """Every try against the 2024 fit: 0 of 9 magnitudes within 3 errors; lambda = 0.940 against 0.22501."""
    meas = X.measured_wolfenstein()
    assert math.isclose(meas["lambda"], 0.22501)
    r = X.try_result("partners", (1, 2, 3))
    assert X.hits(r["V"]) == 0
def test_the_pmns_is_missed() -> None:
    """No sin^2 lies within 3 errors of the measured; the closest is at 5.9 errors."""
    for fam in ((1, 2, 3), (1, 2, 4)):
        p = X.pmns_pulls(X.pmns_result(fam, 0, partners="all")["U"])
        assert all(abs(v) > 3 for v in p.values())
''',
    "observer/particles/test_mixing_broken": '''
from physics.observer.particles import mixing as X
from physics.observer.particles import mixing_broken as B
def test_the_ckm_is_missed() -> None:
    """Against the 2024 fit: no lambda within 2 errors; the closest |V_us| = 0.2376, 18 errors off."""
    full = [x for x in B.all_results() if x[2]["defined"]]
    assert B.lambda_hits(full, 2) == 0
    J = X.measured_wolfenstein()["J"]
    assert all(abs(r["J"]) < J / 10 ** 6 or abs(r["J"]) > 10 ** 2 * J for _, _, r in full)
''',
    "modem/translation/test_families_from_the_side": '''
import math
from physics.modem.translation import families_from_the_side as FS
from physics.data import pdg as PM
TRIPLES = {"charged leptons": ("S003", "S004", "S035")}
def test_the_modems_family_splits_are_smaller_than_every_measured_step() -> None:
    """Each of the measured triple's two steps is larger than every modem split."""
    top = math.log(float(FS.golden() ** 4))
    for name, ids in TRIPLES.items():
        m = [PM.mass(i).value for i in ids]
        assert all(math.log(b / a) > top for a, b in zip(m, m[1:]))
''',
}

SAID_LEFT_ALONE = '''
import math
from physics.observer.particles import mixing as X
from physics.observer.particles import hand_pairing as H
from physics.data import pdg as PM
def test_the_partners_v_has_an_exact_one() -> None:
    """The partners' V: an exact 1 and a rotation, J = 0 (a fact of the package; that it is the CKM is a target)."""
    r = X.try_result("partners", (1, 2, 3))
    assert abs(r["J"]) < 1e-12
def test_seven_earlier_rules_miss_two_ninths() -> None:
    """Seven earlier rules miss 2/9 on the leptons (the package's own number, no measured value read)."""
    assert len(H.lepton_rules_tried()) == 8
def test_the_measured_triple_has_three_masses() -> None:
    """A fact of the PDG's table: three different masses."""
    assert len({PM.mass(i).value for i in ("S003", "S004", "S035")}) == 3
'''


def test_the_guard_sees_a_miss_said_in_words() -> None:
    """The four misses the fifth reading was added for (15 Dec), as they were written, trip the guard: a name or
    docstring that says the miss (missed, n errors off, smaller than every measured) on a test that reads a measured
    value, through a package module that imports the data (mixing.measured_wolfenstein, pmns_pulls) or from the data
    module itself. A fact of the package that reads no measured value though its words say miss, and a fact of the
    measured table alone, do not."""
    assert misses_written_as_passes(SAID_IN_WORDS["observer/particles/test_mixing"]) == [
        "test_the_ckm_is_missed", "test_the_pmns_is_missed"]
    for name in ("observer/particles/test_mixing_broken", "modem/translation/test_families_from_the_side"):
        assert misses_written_as_passes(SAID_IN_WORDS[name]), name
    assert misses_written_as_passes(SAID_LEFT_ALONE) == []


# The three the sixth reading was added for (15 Dec), cut down to their imports and the asserts that held the miss, as
# they stood before their split; and facts whose words say miss and whose calls read no measured value.
FOLLOWED_CALLS = {
    "observer/particles/test_hand_pairing": '''
from physics.observer.particles import hand_pairing as H
def test_quark_rule_misses() -> None:
    """Q3, Q4: no hit for delta or r in any branch at either scale, under either amplitude law."""
    for law in H.R_LAWS:
        v = H.quark_verdict(law)
        assert 4.05 < v["up"]["delta_ratio"] < 4.06 and 2.38 < v["down"]["delta_ratio"] < 2.39
''',
    "observer/atoms/test_hydrogen": '''
from physics.observer.atoms import hydrogen
def test_ONE_023_scale_ratio_audit_miss_and_triangle_scaling() -> None:
    """Neither alpha^-1 nor m_p/m_e is hit within 1% by single-k Lambda/Sigma spectral ratios."""
    sa = hydrogen.scale_ratio_audit()
    assert sa["alpha_inv_comparison"]["lambda_plus_sigma_best"]["hit_1pct"] is False
def test_scale_ratio_audit_pins_alpha_and_mass_ratio() -> None:
    """The best single-k ratios miss alpha^-1 by 1.914093 per cent and m_p/m_e by 2.461141 per cent."""
    sa = hydrogen.scale_ratio_audit()
    assert abs(float(sa["alpha_inv_comparison"]["lambda_plus_sigma_best"]["abs_rel_error"]) - 0.01914093365444844) < 1e-6
''',
}

CALLS_LEFT_ALONE = '''
import math
from physics.math import alphabet
from physics.modem.translation import walk_spin as WS
from physics.observer.particles import hand_pairing as H
def test_seven_earlier_rules_miss_two_ninths() -> None:
    """Seven earlier rules miss 2/9 on the leptons (the package's own number; no call reads a measured value)."""
    assert len(H.lepton_rules_tried()) == 8
def test_the_years_link_amplitude_with_the_miss_of_the_12_x() -> None:
    """Holds (P7), with the miss of the 12 X (the package's own roots)."""
    assert WS.year_amplitude is not None
def test_a_miss_by_ten_in_units_of_the_turn() -> None:
    """A miss by ten in units of 1/(2 pi): the turn is config's given, not a measured value."""
    assert math.isclose(alphabet.turn() * 8 / 5, 10.05, abs_tol=10 ** -2)
'''


def test_the_guard_follows_the_calls() -> None:
    """The three misses the sixth reading was added for (15 Dec), as they were written, trip the guard: a name or
    docstring that says the miss, on a test whose measured value is read by the package two or three calls down
    (hand_pairing.quark_verdict -> compare -> quark_angle.triple; hydrogen.scale_ratio_audit). Facts whose words say
    miss and whose calls read no measured value within DEPTH calls do not (lepton_rules_tried; walk_spin, whose
    modules reach the data only further down; alphabet.turn, which reads config's turn, a given, not a measured value)."""
    assert misses_written_as_passes(FOLLOWED_CALLS["observer/particles/test_hand_pairing"]) == ["test_quark_rule_misses"]
    assert misses_written_as_passes(FOLLOWED_CALLS["observer/atoms/test_hydrogen"]) == [
        "test_ONE_023_scale_ratio_audit_miss_and_triangle_scaling", "test_scale_ratio_audit_pins_alpha_and_mass_ratio"]
    assert misses_written_as_passes(CALLS_LEFT_ALONE) == []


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


def test_no_miss_is_pinned_in_the_package() -> None:
    """No module of the package sets a band round a known miss (pdg_views' rows 'off on purpose' with a miss_tol, until
    15 Dec): a row the package does not reach is a target row, shown with its number, and its agreement is a test marked
    an expected failure."""
    found = []
    for f in sorted(HERE.parent.rglob("*.py")):
        if HERE in f.parents:
            continue
        found += [f"{f.relative_to(HERE.parent)}:{x}" for x in misses_pinned_in_the_package(f.read_text())]
    assert found == [], f"a miss pinned in the package (rule 14: a target row and an expected failure): {found}"


def test_the_method_is_named_everywhere() -> None:
    """The method's name (physics in Git) stands in every front-door document, and its rules in one: METHOD.md (generated from
    procedure/rules.toml) states the method and its expected failures; README, CONTRIBUTING and AGENTS name it
    (16 Dec: one source; test_procedure::test_the_front_door_restates_no_principle owns the link to METHOD.md and
    checks they restate no rule)."""
    root = HERE.parents[3]
    method = (root / "METHOD.md").read_text().lower()
    assert "physics in git" in method and "test-driven physics" in method and "expected failure" in method, "METHOD.md"
    # the method's name is physics in Git; test-driven physics is its first tool (the owner, 19 Dec)
    for name in ("CONTRIBUTING.md", "README.md", "AGENTS.md"):
        text = (root / name).read_text()
        assert "physics in git" in text.lower(), name
    for name in ("CONTRIBUTING.md", "AGENTS.md"):
        assert "test-driven physics" in (root / name).read_text().lower(), name


def test_every_target_is_watched() -> None:
    """A target can be reached by a change in a module its tests do not import, and rule 1 runs only the touched tests;
    so tools/targets_watch.py runs every expected failure of the package on its own, and must list exactly the set the
    papers count: test_paper's expected_failures_by_module (by module, test_one_text's included) and appendix B's
    reading (by test function, test_one_text's added). A target added, dropped or renamed is watched at once."""
    import importlib.util
    from collections import Counter
    from physics.tests import test_paper
    path = HERE.parents[3] / "tools" / "targets_watch.py"
    assert path.exists(), "no watch on the targets: tools/targets_watch.py"
    spec = importlib.util.spec_from_file_location("targets_watch", path)
    assert spec is not None and spec.loader is not None
    watch = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(watch)
    listed = watch.targets()                                   # [(dotted module, test function)], read without import
    assert len(listed) == len(set(listed)), "a target listed twice"
    assert set(watch.SLOW) <= set(listed), sorted(set(watch.SLOW) - set(listed))       # --fast skips targets only
    pins = {f.stem[len("test_"):] for f in HERE.rglob("test_*.py") if test_paper._pins_of(ast.parse(f.read_text()))}
    non_pin_mods = sorted({m for m, _ in listed if m.rsplit(".", 1)[1][len("test_"):] not in pins})
    stem_counts = Counter(m.rsplit(".", 1)[1][len("test_"):] for m in non_pin_mods)
    def _mod_key(m: str) -> str:
        parts = m.split(".")
        stem = parts[-1][len("test_"):]
        return f"{parts[-2]}/{stem}" if stem_counts[stem] > 1 else stem
    papers = +Counter(_mod_key(m) for m, _ in listed if m.rsplit(".", 1)[1][len("test_"):] not in pins)    # a pin module is watched, counted with its table
    assert papers == test_paper.expected_failures_by_module(), (papers, test_paper.expected_failures_by_module())
    appendix_b = set()                                         # the reading of test_the_articles_appendices_cover_the_package
    for f in HERE.rglob("test_*.py"):
        if f.name == "test_targets.py":
            continue
        appendix_b |= {(f, x.name) for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, ast.FunctionDef)
                       and x.name.startswith("test_") and any("expected_failure" in ast.unparse(d) for d in x.decorator_list)}
    dotted = {("physics.tests." + ".".join(f.relative_to(HERE).with_suffix("").parts), n) for f, n in appendix_b}
    assert set(listed) == dotted, (sorted(set(listed) - dotted), sorted(dotted - set(listed)))


def test_one_mark_for_every_target() -> None:
    """Every expected failure carries the one mark of tests/targets.py, so a reached target raises TargetReached and the
    watch tells it from an error: no test module defines an expected_failure of its own."""
    own = sorted(str(f.relative_to(HERE)) for f in HERE.rglob("test_*.py") if f.name != "test_targets.py"
                 and any(isinstance(x, ast.FunctionDef) and x.name == "expected_failure"
                         for x in ast.walk(ast.parse(f.read_text()))))
    assert own == [], f"an expected_failure of its own (import it from physics.tests.targets): {own}"

# What counts as a target not reached (18 Dec, after run 2796's "exception-type masking artifacts"): the mark used to
# take any AssertionError, AttributeError, ImportError or ValueError, so under changed settings a crash of one type was
# swallowed as "expected" and a crash of another showed as FAIL. The rule is stated here, fixture by fixture.

def _verdict(body: Callable[[], None]) -> str:
    """How run_module reports one marked test with this body: 'xfail', 'FAIL' or 'ok'."""
    import contextlib
    import io
    from physics.tests.targets import expected_failure
    sink = io.StringIO()
    with contextlib.redirect_stdout(sink):
        rc = run_module({"test_fixture": expected_failure("the reason")(body)})
    word = sink.getvalue().split()[0]
    assert (rc == 1) == (word == "FAIL"), (rc, sink.getvalue())
    return word


def _package_code(source: str) -> Callable[[], None]:
    """A function whose code sits in a file of the package, not of the tests (for a failure that is the package's)."""
    ns: dict = {}
    exec(compile(source, str(HERE.parent / "modem" / "a_fixture.py"), "exec"), ns)   # noqa: S102 - a fixture
    return ns["f"]


def test_a_crash_is_not_an_expected_failure() -> None:
    """An expected failure is a target not reached. A marked test that crashes (any exception that is not the target's
    own miss) is a FAIL, whatever its type: KeyError, ZeroDivisionError, RuntimeError, ValueError, TypeError,
    IndexError, an AttributeError on a value, an ImportError of something outside the package."""
    def key() -> None:
        {}["no such key"]
    def zero() -> None:
        1 / 0
    def runtime() -> None:
        raise RuntimeError("the solver did not converge")
    def value() -> None:
        raise ValueError("a setting out of range")
    def type_() -> None:
        len(3)                                                              # type: ignore[arg-type]
    def index() -> None:
        [][0]
    def attribute_of_a_value() -> None:
        None.share                                                          # type: ignore[attr-defined]
    def import_from_outside() -> None:
        import no_such_distribution_xyz                                     # type: ignore[import-not-found]  # noqa: F401
    for body in (key, zero, runtime, value, type_, index, attribute_of_a_value, import_from_outside):
        assert _verdict(body) == "FAIL", body.__name__


def test_a_crash_before_the_target_is_not_an_expected_failure() -> None:
    """A test whose target would be missed, but which crashes on an unrelated ValueError before it reaches its
    assertion, is a FAIL: the miss was never stated."""
    def body() -> None:
        n = int("thirty")                                                   # the unrelated crash
        assert n == 31                                                      # the target, never reached
    assert _verdict(body) == "FAIL"


def test_a_failure_inside_the_package_is_not_an_expected_failure() -> None:
    """The miss is the test's own statement. An assertion that fails inside the package (a guard of the package's own),
    or an import that fails inside the package (a module that is there and broken), is a FAIL."""
    guard = _package_code("def f():\n    assert 1 == 2, 'a guard of the package'\n")
    broken = _package_code("def f():\n    from physics.math import no_such_module_xyz\n")
    def by_guard() -> None:
        guard()
        assert False, "the target"
    def by_broken_import() -> None:
        broken()
    assert _verdict(by_guard) == "FAIL"
    assert _verdict(by_broken_import) == "FAIL"


def test_an_assertion_miss_is_an_expected_failure() -> None:
    """A marked test whose own assertion about the target fails is an expected failure, with its reason."""
    from physics.tests.targets import expected_failure
    def body() -> None:
        assert 0.511 == 0.5, "the target"
    assert _verdict(body) == "xfail"
    assert expected_failure("the reason")(body)() == "expected failure: the reason"


def test_what_the_package_does_not_have_is_an_expected_failure() -> None:
    """A target can be missed because the package does not have the thing yet. Three ways state that, and each is an
    expected failure: the test itself names a module or a module's function of the package that is not there (the
    import or the attribute fails on the test's own line); the package says so with NotImplementedError; or the test
    marks the one call whose refusal is the miss with `refused`."""
    from physics.tests.targets import refused
    def no_module() -> None:
        from physics.observer import no_such_module_xyz                     # type: ignore[attr-defined]  # noqa: F401
    def no_submodule() -> None:
        import physics.no_such_package_xyz.thing                            # type: ignore[import-not-found]  # noqa: F401
    def no_function() -> None:
        from physics import config
        config.no_such_function_xyz()                                       # type: ignore[attr-defined]
    def not_built() -> None:
        raise NotImplementedError("the package has no ions")
    def the_package_refuses() -> None:
        with refused(ValueError):
            raise ValueError("no surface outside the clock's stop: no echoes")
    for body in (no_module, no_submodule, no_function, not_built, the_package_refuses):
        assert _verdict(body) == "xfail", body.__name__
    def another_type_inside_refused() -> None:
        with refused(ValueError):
            {}["no such key"]
    assert _verdict(another_type_inside_refused) == "FAIL"


def test_a_reached_target_is_flagged() -> None:
    """A marked test whose body passes raises TargetReached (a FAIL in run_module, REACHED in the watch), also when it
    is called from inside another marked test."""
    from physics.tests.targets import TargetReached, expected_failure
    def body() -> None:
        assert 1 + 1 == 2
    assert _verdict(body) == "FAIL"
    marked = expected_failure("the reason")(body)
    try:
        marked()
    except TargetReached as e:
        assert "remove its expected-failure mark" in str(e)
    else:
        raise AssertionError("a reached target was not flagged")
    assert _verdict(marked) == "FAIL"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
