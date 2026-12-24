"""Firm rule 10 (14 Dec): a number appears only as the output of a tested law, at the storey that first builds it or
where it meets a measurement, never on its own; formulas, not lists of values. This module scans the package for BARE
numbers and holds their count per module as a ratchet (`numbers_baseline.json`).

The rule as coded (an `ast` walk over `physics/**/*.py`, not `tests/`):

A NUMBER is one of
  - a numeric literal (int, float, complex; not a bool), with its sign: `-0.25` is one number;
  - `a / b` with `a` and `b` numeric literals: `2 / 9` is one number, the ratio;
  - `Fraction(a)`, `Fraction(a, b)`, `Fraction("a/b")` of literals: `Fraction(2, 9)` is one number;
  - `sqrt(a)` (any `sqrt`: math, numpy, mpmath) of a literal: one number.
A table of numbers (a tuple, list, dict or set of them) is as many numbers as it has entries.

A number is ALLOWED, and not bare, when its value is
  - an integer n with |n| <= 12: the storeys E0 to E12 and every count below the last one (the nine reflections, the
    eight nodes, the four links, the twelve of the last storey); 2.0 counts as 2;
  - one half, +-1/2: the half of an event of two;
  - a power of ten, 10^k for any whole k: a decimal prefix, a scale or a tolerance carries no physics;
  - the root of an allowed number, sqrt(n): the operation is written and its argument is a count.
Everything else is BARE: 1/3, 2/9, 30, 120, 240, 248, 0.14837, sqrt(0.2312). A count above twelve is built by the code
that counts it (`len(roots)`, `DAY`), a ratio by the counts it divides; written out, it is a number on its own.

NOT scanned, by place:
  - `config.py`, the ledger: its numbers are the put-ins and numerics, each with its kind and price;
  - the data modules, every module in `data/` (`physics.data`): where a number meets a measurement (rule 3);
  - numerics settings, which are not physics: the value assigned to a name, passed to a keyword, given as a
    parameter's default, or looped over by a `for`, when a part of the name (split at "_", any case) is in NUMERICS
    below: tolerances, iteration and step counts, the size of the computing net or basis (`L`, `l_box`, `n_quad`),
    Monte Carlo settings, print precision and drawing sizes and colours.

The one way out for a single number is a marker on its line: `# number: <reason>`, the reason counted and priced in
the words after the colon. There is no other exemption.

The ratchet: `numbers_baseline.json` holds the count of bare numbers per module. The test fails when a module's count
grows or a module not in the baseline has a bare number; it fails too when a count falls and the baseline is not
lowered with it, so the baseline stays honest. Lower it with
    python -m physics.tests.test_numbers --lower
which writes the lower counts and refuses to raise any (with no baseline file it writes the first one).

Run directly: python -m physics.tests.test_numbers
"""
from __future__ import annotations

import ast
import json
import math
import os
import sys
import time
from fractions import Fraction
from functools import lru_cache

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))          # the package, physics/
BASELINE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "numbers_baseline.json")
LEDGER_AND_DATA = {"config.py"}                                                # plus every module in data/
NUMERICS = {"tol", "tols", "tolerance", "eps", "epsilon", "rtol", "atol",                     # tolerances
            "step", "steps", "dt", "dtau", "iter", "iters", "maxiter", "trials", "krylov",           # iterations
            "grid", "size", "sizes", "maxsize", "l", "box", "quad", "basis", "points", "chunk", "batch",  # nets, bases
            "seed", "samples", "walkers", "burn", "meas", "blocks",                                 # Monte Carlo
            "dpi", "digits", "dps", "prec", "precision",                                            # print, precision
            "width", "height", "pad", "fontsize", "figsize", "lw", "linewidth", "col", "color", "colour", "rgb"}
MARKER = "# number:"
SMALL = 12


def _numerics_name(name: str | None) -> bool:
    return bool(name) and any(part in NUMERICS for part in name.lower().split("_"))


def _target_names(t: ast.AST) -> list[str]:
    if isinstance(t, ast.Name):
        return [t.id]
    if isinstance(t, ast.Attribute):
        return [t.attr]
    if isinstance(t, (ast.Tuple, ast.List)):
        return [n for e in t.elts for n in _target_names(e)]
    return []


def _literal(node: ast.AST):
    """The value of a signed numeric literal, or None."""
    sign = 1
    while isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        sign = -sign if isinstance(node.op, ast.USub) else sign
        node = node.operand
    if isinstance(node, ast.Constant) and type(node.value) in (int, float, complex):
        return sign * node.value
    return None


def _func_name(f: ast.AST) -> str:
    return f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else ""


def _number(node: ast.AST):
    """(kind, value) when the node is one number in the sense of the rule, else None. kind 'sqrt' carries the radicand."""
    v = _literal(node)
    if v is not None:
        return ("lit", v)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        a, b = _literal(node.left), _literal(node.right)
        if a is not None and b is not None and b != 0 and not isinstance(a, complex) and not isinstance(b, complex):
            return ("lit", Fraction(a) / Fraction(b))
    if isinstance(node, ast.Call) and not node.keywords and 1 <= len(node.args) <= 2:
        name = _func_name(node.func)
        if name == "Fraction":
            args = [_literal(a) if not (isinstance(a, ast.Constant) and isinstance(a.value, str)) else a.value
                    for a in node.args]
            if all(a is not None and not isinstance(a, complex) for a in args):
                try:
                    return ("lit", Fraction(*args) if len(args) == 2 else Fraction(args[0]))
                except (ValueError, ZeroDivisionError, TypeError):
                    return None
        if name == "sqrt" and len(node.args) == 1:
            a = _literal(node.args[0])
            if a is not None:
                return ("sqrt", a)
    return None


def allowed(value) -> bool:
    """The allow list: |n| <= 12 whole, +-1/2, a power of ten."""
    if isinstance(value, complex):
        return allowed(value.real) and allowed(value.imag)
    try:
        q = Fraction(value)
    except (ValueError, OverflowError):
        return False                                                             # inf, nan: not a count
    if q.denominator == 1 and abs(q) <= SMALL:
        return True
    if abs(q) == Fraction(1, 2):
        return True
    a = abs(float(q))
    return a > 0 and abs(a / 10.0 ** round(math.log10(a)) - 1) < 1e-12


def _bare(kind_value) -> bool:
    kind, v = kind_value
    return not allowed(v)                                                        # sqrt(a) is bare exactly when a is


def _skipped_values(tree: ast.AST) -> set[int]:
    """ids of the value nodes that are numerics settings (by the name they are assigned or passed to)."""
    skip: set[int] = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign) and any(_numerics_name(x) for t in n.targets for x in _target_names(t)):
            skip.add(id(n.value))
        elif isinstance(n, (ast.AnnAssign, ast.AugAssign)) and n.value is not None \
                and any(_numerics_name(x) for x in _target_names(n.target)):
            skip.add(id(n.value))
        elif isinstance(n, ast.For) and any(_numerics_name(x) for x in _target_names(n.target)):
            skip.add(id(n.iter))
        elif isinstance(n, ast.keyword) and _numerics_name(n.arg):
            skip.add(id(n.value))
        elif isinstance(n, ast.arguments):
            pos = n.posonlyargs + n.args
            for a, d in zip(pos[len(pos) - len(n.defaults):], n.defaults):
                if _numerics_name(a.arg):
                    skip.add(id(d))
            for a, d in zip(n.kwonlyargs, n.kw_defaults):
                if d is not None and _numerics_name(a.arg):
                    skip.add(id(d))
    return skip


def bare_in_source(source: str) -> list[tuple[int, str]]:
    """The bare numbers of one module's source, as (line, text)."""
    tree = ast.parse(source)
    lines = source.splitlines()
    skip = _skipped_values(tree)
    hits: list[tuple[int, str]] = []

    def marked(node: ast.AST) -> bool:
        return any(MARKER in lines[i - 1] and lines[i - 1].split(MARKER, 1)[1].strip()
                   for i in range(node.lineno, (node.end_lineno or node.lineno) + 1))

    def visit(node: ast.AST) -> None:
        if id(node) in skip:
            return
        num = _number(node) if isinstance(node, ast.expr) else None
        if num is not None:
            if _bare(num) and not marked(node):
                hits.append((node.lineno, ast.unparse(node)))
            return
        for child in ast.iter_child_nodes(node):
            visit(child)

    visit(tree)
    return sorted(hits)


def _scanned(rel: str) -> bool:
    return rel not in LEDGER_AND_DATA and not rel.startswith("data/")


@lru_cache(maxsize=1)
def scan() -> dict[str, tuple[tuple[int, str], ...]]:
    """Every module of the package with bare numbers: relative path -> its hits."""
    out: dict[str, tuple[tuple[int, str], ...]] = {}
    for d, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(x for x in dirs if x not in ("tests", "__pycache__"))
        for f in sorted(files):
            if not f.endswith(".py"):
                continue
            rel = os.path.relpath(os.path.join(d, f), ROOT).replace(os.sep, "/")
            if not _scanned(rel):
                continue
            with open(os.path.join(d, f), encoding="utf-8") as fh:
                hits = bare_in_source(fh.read())
            if hits:
                out[rel] = tuple(hits)
    return out


def load_baseline() -> dict[str, int]:
    if not os.path.exists(BASELINE):
        return {}
    with open(BASELINE, encoding="utf-8") as fh:
        return json.load(fh)["modules"]


def _write_baseline(counts: dict[str, int]) -> None:
    body = {"rule": "firm rule 10: bare numbers per module; may only fall (tests/test_numbers.py)",
            "total": sum(counts.values()),
            "modules": dict(sorted(counts.items()))}
    with open(BASELINE, "w", encoding="utf-8") as fh:
        json.dump(body, fh, indent=1)
        fh.write("\n")


def ratchet(base: dict[str, int], now: dict[str, int]) -> tuple[dict, dict]:
    """(grew, fell): the modules above their baseline, a new module counting from nought, and those below it."""
    grew = {rel: (base.get(rel, 0), n) for rel, n in now.items() if n > base.get(rel, 0)}
    fell = {rel: (n, now.get(rel, 0)) for rel, n in base.items() if now.get(rel, 0) < n}
    return grew, fell


def test_ratchet_both_ways() -> None:
    """A count that grows fails, a new module with a hit fails, a count that falls asks for the baseline to fall."""
    base = {"a.py": 3, "b.py": 2}
    assert ratchet(base, {"a.py": 3, "b.py": 2}) == ({}, {})
    assert ratchet(base, {"a.py": 4, "b.py": 2}) == ({"a.py": (3, 4)}, {})
    assert ratchet(base, {"a.py": 3, "b.py": 2, "c.py": 1}) == ({"c.py": (0, 1)}, {})
    assert ratchet(base, {"a.py": 3}) == ({}, {"b.py": (2, 0)})
    assert ratchet(base, {"a.py": 1, "b.py": 5}) == ({"b.py": (2, 5)}, {"a.py": (3, 1)})


def test_rule_on_examples() -> None:
    """The rule on hand-made lines: what is a number, what is allowed, what is exempt."""
    src = "\n".join([
        "from fractions import Fraction",
        "import math",
        "A = Fraction(2, 9)",                       # bare: 2/9
        "B = 2 / 9",                                # bare: 2/9
        "C = 240",                                  # bare: a count above twelve
        "D = (Fraction(1, 3), Fraction(2, 3))",     # bare twice: a table of two
        "E = -0.25",                                # bare, one number with its sign
        "F = math.sqrt(0.2312)",                    # bare: root of a bare number
        "G = math.sqrt(3) / 2",                     # allowed: root of a count, halved
        "H = 12, -7, 1 / 2, 2.0, 1e-12, 1000",      # allowed: small whole, a half, powers of ten
        "TOL = 3e-9",                               # numerics by name
        "def f(x, n_steps=400, *, rtol=5e-7): return x * 30",   # defaults exempt; the 30 is bare
        "f(1, grid=64)",                            # numerics keyword
        "for dt in (0.25, 0.125): pass",            # numerics loop
        "K = 137  # number: the old fine-structure guess, priced in the ledger",
        "P = 137  # number:",                       # a marker with no reason is no marker
        "M = x / 3",                                # a formula: x over three
    ])
    hits = [t for _, t in bare_in_source(src)]
    assert hits == ["Fraction(2, 9)", "2 / 9", "240", "Fraction(1, 3)", "Fraction(2, 3)", "-0.25",
                    "math.sqrt(0.2312)", "30", "137"], hits
    assert allowed(12) and allowed(-12) and not allowed(13) and allowed(Fraction(-1, 2)) and not allowed(Fraction(1, 3))
    assert allowed(1e-15) and allowed(1e6) and not allowed(2e-15) and allowed(3j) and not allowed(0.5 + 0.3j)


def test_no_new_bare_numbers() -> None:
    """The ratchet: no module gains a bare number, no new module has one, and a fall is written into the baseline."""
    grew, fell = ratchet(load_baseline(), {rel: len(h) for rel, h in scan().items()})
    msg = []
    for rel, (was, n) in sorted(grew.items()):
        msg.append(f"{rel}: {was} -> {n} bare numbers; write each as the output of its law, or mark the line "
                   f"'{MARKER} <reason>':")
        msg += [f"    {rel}:{line} {text}" for line, text in scan()[rel]]
    if fell:
        msg.append("fewer bare numbers than the baseline (good): lower it with "
                   "'python -m physics.tests.test_numbers --lower': "
                   + ", ".join(f"{rel} {was} -> {n}" for rel, (was, n) in sorted(fell.items())))
    assert not msg, "\n".join(msg)


def test_scan_stays_under_five_seconds() -> None:
    """The whole bare-number scan stays under five seconds of CPU."""
    scan.cache_clear()
    t0 = time.process_time()   # CPU time: a wall clock fails under a loaded train (5.8 s, 6.0 s seen at load 20)
    scan()
    dt = time.process_time() - t0
    assert dt < 5.0, dt


def print_top_modules() -> None:
    """Print the fifteen modules with the most bare numbers and check scan CPU stays under five seconds."""
    scan.cache_clear()
    t0 = time.process_time()   # CPU time: a wall clock fails under a loaded train (5.8 s, 6.0 s seen at load 20)
    hits = scan()
    dt = time.process_time() - t0
    assert dt < 5.0, dt
    total = sum(len(h) for h in hits.values())
    print(f"    bare numbers: {total} in {len(hits)} modules (scan {dt:.2f} s)")
    for rel, h in sorted(hits.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:15]:
        print(f"    {len(h):5d}  {rel}")


# The counts that are named (physics.math.counts, 15 Dec): module code may no longer type them, nor the chronon's i.
NAMED_COUNTS = {30: "math.counts.DAY", 120: "math.counts.YEAR", 240: "math.counts.ROOT_COUNT", 248: "math.counts.DIMENSION"}
COUNT_HOMES = {"math/counts.py", "math/alphabet.py"}                    # where they are built; plus the ledger and the data


def typed_counts_in_source(source: str) -> list[tuple[int, str]]:
    """The literals of one module's source that type a named count (30, 120, 240, 248, as int or float, with either
    sign) or the chronon's i in any size (1j, 2j; written alphabet.i()), as (line, text). Numerics settings (by name, as in the rule
    above) and lines with a `# number: <reason>` marker pass: a 30 of another meaning (thirty digits, iron-56's thirty
    neutrons) says so on its line. 0j, numpy's complex zero, is no i."""
    tree = ast.parse(source)
    lines = source.splitlines()
    skip = _skipped_values(tree)
    hits: list[tuple[int, str]] = []

    def marked(node: ast.AST) -> bool:
        return any(MARKER in lines[i - 1] and lines[i - 1].split(MARKER, 1)[1].strip()
                   for i in range(node.lineno, (node.end_lineno or node.lineno) + 1))

    def visit(node: ast.AST) -> None:
        if id(node) in skip:
            return
        if isinstance(node, ast.Constant) and type(node.value) in (int, float, complex):
            v = node.value
            typed = v.imag != 0 if isinstance(v, complex) else abs(v) in NAMED_COUNTS
            if typed and not marked(node):
                hits.append((node.lineno, ast.unparse(node)))
            return
        for child in ast.iter_child_nodes(node):
            visit(child)

    visit(tree)
    return sorted(hits)


def typed_counts() -> dict[str, tuple[tuple[int, str], ...]]:
    """Every module (outside counts, alphabet, the ledger and the data) that types a named count or the i."""
    out: dict[str, tuple[tuple[int, str], ...]] = {}
    for d, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(x for x in dirs if x not in ("tests", "__pycache__"))
        for f in sorted(files):
            rel = os.path.relpath(os.path.join(d, f), ROOT).replace(os.sep, "/")
            if not f.endswith(".py") or not _scanned(rel) or rel in COUNT_HOMES:
                continue
            with open(os.path.join(d, f), encoding="utf-8") as fh:
                hits = typed_counts_in_source(fh.read())
            if hits:
                out[rel] = tuple(hits)
    return out


def test_typed_counts_rule_on_examples() -> None:
    """The rule on hand-made lines: 30, 120, 240, 248 and 1j are typed counts; a numerics name or a marker passes."""
    src = "\n".join([
        "A = 30",                                   # the day, typed
        "B = np.zeros(240)",                        # the roots, typed
        "C = 248.0 - x",                            # the dimension, typed as a float
        "D = -120",                                 # the year with a sign
        "E = 2 * 1j",                               # the i, typed
        "F = 0j + x",                               # numpy's complex zero: no i
        "G = sp.N(v, 30)  # number: thirty digits for sympy",
        "H = f(x, n_steps=240)",                    # numerics keyword
        "I = np.exp(2j * x)",                       # the i inside a doubled one, typed
        "K = 31",                                   # not a named count (test_no_new_bare_numbers sees it)
    ])
    assert [t for _, t in typed_counts_in_source(src)] == ["30", "240", "248.0", "120", "1j", "2j"]


def test_module_code_types_no_named_count() -> None:
    """Module code writes the day, the year, the roots and the dimension by name (physics.math.counts) and the chronon's i as
    alphabet.i(): no 30, 120, 240, 248 or typed i (1j, 2j) outside counts.py, alphabet.py, config.py and the data modules."""
    found = typed_counts()
    msg = [f"{rel}:{line} {text}  (write {NAMED_COUNTS.get(abs(int(complex(text).real)) if 'j' not in text else 0, 'alphabet.i()')})"
           for rel, hits in sorted(found.items()) for line, text in hits]
    assert not msg, "\n".join(msg)


def lower_baseline() -> int:
    """Write the lower counts; refuse to raise any. With no baseline yet, write the first one."""
    now = {rel: len(h) for rel, h in scan().items()}
    if not os.path.exists(BASELINE):
        _write_baseline(now)
        print(f"wrote the first baseline: {sum(now.values())} bare numbers in {len(now)} modules")
        return 0
    base = load_baseline()
    grew = sorted(rel for rel, n in now.items() if n > base.get(rel, 0))
    if grew:
        print("refused: the baseline only falls; these modules grew:", ", ".join(grew))
        return 1
    _write_baseline(now)
    print(f"baseline lowered: {sum(base.values())} -> {sum(now.values())}")
    return 0


if __name__ == "__main__":
    if "--lower" in sys.argv[1:]:
        sys.exit(lower_baseline())
    if "--top" in sys.argv[1:]:
        print_top_modules()
        sys.exit(0)
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
