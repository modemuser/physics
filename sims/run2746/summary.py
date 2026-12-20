"""Run 2746: the summary table of the lab notes, from the tests' own rows (tests/atoms/test_nist_levels.py).

    PYTHONPATH=src/python python sims/run2746/summary.py
"""
from physics.tests.atoms import test_nist_levels as T


def rel(a, b):
    return a / b - 1 if isinstance(a, float) and b else float("nan")


def show(name, rows, ours, theirs, err=None, label=lambda r: r[0]):
    n = len(rows)
    num = [r for r in rows if isinstance(ours(r), float)]
    in1 = sum(1 for r in num if abs(rel(ours(r), theirs(r))) < T.TOL)
    inerr = sum(1 for r in num if err and err(r) == err(r) and abs(ours(r) - theirs(r)) <= err(r)) if err else 0
    worst = sorted(num, key=lambda r: -abs(rel(ours(r), theirs(r))))[:6]
    none = [label(r) for r in rows if not isinstance(ours(r), float)]
    print(f"| {name} | {n} | {in1} | {inerr if err else '-'} | "
          + "; ".join(f"{label(r)} {ours(r):.4g} vs {theirs(r):.4g} ({100 * rel(ours(r), theirs(r)):+.0f}%)" for r in worst)
          + (f"; no value: {', '.join(none)}" if none else "") + " |")
    return num


print("| quantity | rows | within 1% | within NIST's error | largest misses |")
print("|---|---|---|---|---|")
for charge, name in ((0, "ground level, atoms"), (1, "ground level, ions")):
    rows = T.ground_rows(charge)
    ok = sum(1 for r in rows if r[-1])
    bad = [f"{r[0]} {r[1]} vs {r[2]}" for r in rows if not r[-1]]
    print(f"| {name} | {len(rows)} | {ok} same term and J | - | " + "; ".join(bad) + " |")
ex = T.excited_rows()
terms = sum(1 for r in ex if isinstance(r[2], tuple) and r[2][0] == r[3][0])
show(f"first level of each multiplicity (term right in {terms})", ex,
     lambda r: r[2][2] if isinstance(r[2], tuple) else None, lambda r: r[3][2], lambda r: r[3][3],
     lambda r: f"{r[0]} {r[1]}")
show("ground term, first interval (cm^-1)", T.interval_rows(), lambda r: r[1], lambda r: r[2], lambda r: r[3])
show("Lande interval ratio", T.ratio_rows(), lambda r: r[1], lambda r: r[2])
show("first ionization (eV)", T.ionization_rows(), lambda r: r[1], lambda r: r[2], lambda r: r[3])
print()
print("Rows:")
for r in ex:
    print("  ", r[0], r[1], r[2], r[3][:3], "ok" if r[-1] else "")
for r in T.interval_rows():
    print("  ", r)
for r in T.ratio_rows():
    print("  ", r)
for r in T.ionization_rows():
    print("  ", r)
