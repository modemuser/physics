"""Run 2213: Z3 (additivity over fine outcomes) from probability as a share of the machine's counts.

Exact: fractions, sympy, integer E8 matrices from physics/. One round. See predictions.md (written first).

A  the count lemma: additivity and coarse readings, exhaustively on small tapes
B  the tower's own tape: meetings <W^t a, b> of two roots, period 30: shares over N days = one day's
C  ties in whole ticks (QUA-112/116): tally at the finest grain vs the coarse race; dependence on the grain
D  the quantum side for Zurek's fine state: A weight = sum of (A, C) weights (QUA-035), no disturbance,
   A a function of C on the support; a non-refining reading as counterexample
E  periodic tapes give rational shares only: the irrational weights of CRY-2027 are no share of a period
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from physics.e8 import ROOTS, CARTAN, I8  # noqa: E402
from physics.tick import tick_matrix, DAY  # noqa: E402

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def share(tape, E):
    T = len(tape)
    return F(sum(1 for l in tape if l in E), T)


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


# ---------------------------------------------------------------- A
say("== A. The count lemma, exhaustively ==")
Omega = (0, 1, 2, 3)
events = [frozenset(c) for r in range(len(Omega) + 1) for c in itertools.combinations(Omega, r)]
parts = list(set_partitions(Omega))
n_tapes = n_checks = 0
bad = 0
for L in range(1, 7):
    for tape in itertools.product(Omega, repeat=L):
        n_tapes += 1
        # additivity on every pair of disjoint events
        for E1 in events:
            for E2 in events:
                if E1 & E2:
                    continue
                n_checks += 1
                if share(tape, E1 | E2) != share(tape, E1) + share(tape, E2):
                    bad += 1
        # every coarse reading g (a set partition): tally of g(l) on the same tape = sum of fine tallies
        for p in parts:
            g = {w: i for i, blk in enumerate(p) for w in blk}
            coarse_tape = [g[l] for l in tape]
            for i, blk in enumerate(p):
                n_checks += 1
                if share(coarse_tape, {i}) != sum(share(tape, {w}) for w in blk):
                    bad += 1
        # positivity and normalisation
        n_checks += 1
        if share(tape, set(Omega)) != 1 or any(share(tape, {w}) < 0 for w in Omega):
            bad += 1
say(f"tapes over 4 labels, length 1..6: {n_tapes} tapes, {len(parts)} coarse readings, {n_checks} checks, failures {bad}")
# Zurek's fine-graining as a coarse reading: labels (A, C) with A = f(C); the A tally forgets C
for M in range(2, 7):
    for m in range(1, M):
        f = lambda j: 0 if j < m else 1
        tape = [(f(j), j) for j in range(M)]  # one period of a balanced tape: each fine label once
        pA0 = share([a for a, _ in tape], {0})
        assert pA0 == sum(share(tape, {(f(j), j)}) for j in range(m)) == F(m, M)
say("Zurek's step as a count: a tape with each fine label (f(j), j) once per period gives p(A=0) = m/M "
    "for every m < M <= 6, as the sum of the fine shares (equal fine counts are an input here, from envariance)")

# ---------------------------------------------------------------- B
say("\n== B. The tower's tape: meetings of two roots under the tick W ==")
W = tick_matrix()
P = [I8.copy()]
for _ in range(DAY):
    P.append(W @ P[-1])
say("W^30 = 1:", bool((P[30] == I8).all()), "; smallest period:", next(n for n in range(1, 31) if (P[n] == I8).all()))
R = np.array(ROOTS, dtype=np.int64)              # 240 x 8
G = R @ CARTAN                                     # rows: <., r> as a row functional
# value[t][a][b] = <W^t a, b>
vals = np.stack([(P[t] @ R.T).T @ G.T for t in range(DAY)])   # (30, 240, 240)
say("values taken:", sorted(set(np.unique(vals).tolist())))
# periodicity: values over N days are the day's values repeated, so shares over N days = one day's
ok_period = True
for t in range(DAY):
    if not (np.linalg.matrix_power(W, t + DAY) == P[t]).all() or not (np.linalg.matrix_power(W, t + 2 * DAY) == P[t]).all():
        ok_period = False
say("W^(t+30) = W^(t+60) = W^t for all t < 30:", ok_period, "=> p_N = p_1 for every N, exactly, for every pair")

share_ticks = set()        # share of a value among the 30 ticks of a day
share_meet = set()         # share of a value among the meeting ticks (value != 0)
coarse_ok = True
n_meet = set()
for a in range(240):
    for b in range(240):
        tape = vals[:, a, b].tolist()
        for v in set(tape):
            share_ticks.add(F(tape.count(v), DAY))
        mt = [v for v in tape if v != 0]
        n_meet.add(len(mt))
        if mt:
            for v in set(mt):
                share_meet.add(F(mt.count(v), len(mt)))
            # coarse reading: the sign; tally of signs = sum of tallies of values
            sg = [1 if v > 0 else -1 for v in mt]
            if F(sg.count(1), len(sg)) != sum(F(mt.count(v), len(mt)) for v in (1, 2)):
                coarse_ok = False
say("coarse reading (sign of the meeting) = sum of fine shares (values 1, 2) for all 57,600 pairs:", coarse_ok)
say("meeting ticks a day (value != 0) take the counts:", sorted(n_meet))
st = sorted(share_ticks)
say("shares of a value among the 30 ticks:", ", ".join(str(x) for x in st))
dens = sorted({x.denominator for x in st})
say("  denominators:", dens, "; 1/3 present:", F(1, 3) in share_ticks, "; 2/3 present:", F(2, 3) in share_ticks,
    "; 1/4 present:", F(1, 4) in share_ticks, "; 1/2:", F(1, 2) in share_ticks)
sm = sorted(share_meet)
say("shares of a value among the meeting ticks:", ", ".join(str(x) for x in sm))
say("  denominators:", sorted({x.denominator for x in sm}), "; 1/4 present:", F(1, 4) in share_meet,
    "; 1/3 present:", F(1, 3) in share_meet)

# ---------------------------------------------------------------- C
say("\n== C. Ties in whole ticks ==")
q = sp.symbols("q", positive=True)


def tally_drop(qs, groups):
    """Finest grain: a tick is a marked meeting iff exactly one fine outcome fires; ties dropped there."""
    n = len(qs)
    w = [qs[j] * sp.prod([1 - qs[i] for i in range(n) if i != j]) for j in range(n)]
    Z = sum(w)
    return [sp.simplify(sum(w[j] for j in g) / Z) for g in groups]


def tally_split(qs, groups):
    """Finest grain: a tick with firing set F (|F| >= 1) gives 1/|F| to each member."""
    n = len(qs)
    credit = [0] * n
    Z = 0
    for Fs in itertools.product((0, 1), repeat=n):
        k = sum(Fs)
        if k == 0:
            continue
        pr = sp.prod([qs[i] if Fs[i] else 1 - qs[i] for i in range(n)])
        Z += pr
        for i in range(n):
            if Fs[i]:
                credit[i] += pr / k
    return [sp.simplify(sum(credit[j] for j in g) / Z) for g in groups]


def coarse_race(qs, groups, split=False):
    """The reading as a race of the GROUPS: a group fires if any member fires; ties decided between groups."""
    Qg = [1 - sp.prod([1 - qs[j] for j in g]) for g in groups]
    return tally_split(Qg, [[i] for i in range(len(groups))]) if split else tally_drop(Qg, [[i] for i in range(len(groups))])


for (m, M) in ((1, 3), (1, 4), (2, 5), (3, 4)):
    qs = [q] * M
    groups = [list(range(m)), list(range(m, M))]
    td = tally_drop(qs, groups)[0]
    ts = tally_split(qs, groups)[0]
    cr = sp.factor(coarse_race(qs, groups)[0])
    crs = sp.factor(coarse_race(qs, groups, split=True)[0])
    say(f"m/M = {m}/{M}, equal fine clocks q: tally (ties dropped at the finest grain) = {td}; tally (ties split) = {ts}")
    say(f"   coarse race, ties dropped between groups = {cr}  ~ {sp.series(cr, q, 0, 3).removeO()}")
    say(f"   coarse race, ties split between groups   = {crs}  ~ {sp.series(crs, q, 0, 3).removeO()}")

# unequal fine clocks: Z3 still holds (the tally is additive by construction), what moves is each fine share
q1, q2, q3 = sp.symbols("q1 q2 q3", positive=True)
fine = tally_drop([q1, q2, q3], [[0], [1], [2]])
coarse = tally_drop([q1, q2, q3], [[0, 1], [2]])
say("unequal fine clocks q1,q2,q3: coarse tally {0,1} - (fine 0 + fine 1) =",
    sp.simplify(coarse[0] - fine[0] - fine[1]), "(Z3 holds); fine share 0 =", sp.factor(fine[0]))

# the grain: split one outcome X into two finer X1, X2 with 1 - (1 - r)^2 = q, beside Y firing with q
r = 1 - sp.sqrt(1 - q)
x_coarse = tally_drop([q, q], [[0], [1]])[0]
x_fine = sp.simplify(tally_drop([r, r, q], [[0, 1], [2]])[0])
say("grain dependence: X and Y each fire with q. Tally with X a finest label: p(X) =", x_coarse,
    "; with X marked as two finer labels X1, X2 (each r, 1-(1-r)^2 = q): p(X) =", x_fine,
    " ~ ", sp.series(x_fine, q, 0, 3).removeO())
say("   (same ticks, same firing of X; only the grain at which ties are dropped moved)")

# ---------------------------------------------------------------- D
say("\n== D. The quantum side: Zurek's fine state ==")


def fine_state(m, M):
    psi = sp.zeros(2 * M * M, 1)
    for j in range(M):
        k = 0 if j < m else 1
        psi[(k * M + j) * M + j] = 1 / sp.sqrt(M)
    return psi


def reduce(rho_full, dims, keep):
    """Partial trace keeping the listed factors (exact)."""
    n = len(dims)
    idx = list(itertools.product(*[range(d) for d in dims]))
    pos = {t: i for i, t in enumerate(idx)}
    kd = [dims[i] for i in keep]
    kidx = list(itertools.product(*[range(d) for d in kd]))
    kpos = {t: i for i, t in enumerate(kidx)}
    out_ = sp.zeros(len(kidx), len(kidx))
    for t in idx:
        for u in idx:
            if all(t[i] == u[i] for i in range(n) if i not in keep):
                v = rho_full[pos[t], pos[u]]
                if v != 0:
                    out_[kpos[tuple(t[i] for i in keep)], kpos[tuple(u[i] for i in keep)]] += v
    return out_


allok = True
for M in range(2, 7):
    for m in range(1, M):
        psi = fine_state(m, M)
        rho = psi * psi.T
        dims = (2, M, M)
        rA = reduce(rho, dims, [0])
        rAC = reduce(rho, dims, [0, 1])
        wA = [rA[k, k] for k in range(2)]
        wAC = {(k, j): rAC[k * M + j, k * M + j] for k in range(2) for j in range(M)}
        # QUA-035's shows_is_sum on the diagonal: A weight = sum over C (and E) of the joint weights
        c1 = all(sp.simplify(wA[k] - sum(wAC[(k, j)] for j in range(M))) == 0 for k in range(2))
        # A a function of C on the support
        c2 = all(wAC[(k, j)] == 0 for k in range(2) for j in range(M) if k != (0 if j < m else 1))
        # no disturbance: read C first (Lueders, dephase C), A's weights unchanged
        rho_afterC = sp.zeros(*rho.shape)
        for j in range(M):
            Pj = sp.zeros(2 * M * M, 2 * M * M)
            for k in range(2):
                for e in range(M):
                    i = (k * M + j) * M + e
                    Pj[i, i] = 1
            rho_afterC += Pj * rho * Pj
        rA2 = reduce(rho_afterC, dims, [0])
        c3 = all(sp.simplify(rA2[k, k] - wA[k]) == 0 for k in range(2))
        c4 = wA[0] == sp.Rational(m, M)
        allok &= c1 and c2 and c3 and c4
say("for all m < M <= 6: A weight = sum of (A, C) weights; A = f(C) on the support; reading C first leaves "
    "A's weights unchanged; A weight = m/M:", allok)
# counterexample: a 'fine' reading that does not refine A: read A in the X basis together with C
m, M = 1, 3
psi = fine_state(m, M)
rho = psi * psi.T
Hd = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
plus, minus = Hd[:, 0], Hd[:, 1]
rho_after = sp.zeros(*rho.shape)
for vec in (plus, minus):
    for j in range(M):
        cj = sp.zeros(M, 1); cj[j] = 1
        proj = sp.kronecker_product(vec * vec.T, cj * cj.T, sp.eye(M))
        rho_after += proj * rho * proj
rAx = reduce(rho_after, (2, M, M), [0])
say("counterexample (m/M = 1/3): read (A in the +/- basis, C) instead of (A, C): A's weights become",
    [sp.nsimplify(rAx[k, k]) for k in range(2)], "against", [sp.Rational(1, 3), sp.Rational(2, 3)],
    "-> a reading that does not refine A's labels does not add up to A")

# ---------------------------------------------------------------- E
say("\n== E. Periodic tapes give rational shares only ==")
weights = {
    "3/8 + sqrt2/4 (P3 halves, CRY-2027)": sp.Rational(3, 8) + sp.sqrt(2) / 4,
    "(3 + sqrt5)/8 (icosian, CRY-2027)": (3 + sp.sqrt(5)) / 8,
    "(5 - sqrt5)/8 (icosian, CRY-2027)": (5 - sp.sqrt(5)) / 8,
}
for name, w in weights.items():
    say(f"{name}: rational = {w.is_rational}; nearest share k/30 = {F(round(float(w) * 30), 30)} "
        f"(off by {float(w) - round(float(w) * 30) / 30:+.4f}); nearest k/120 off by {float(w) - round(float(w) * 120) / 120:+.4f}")
for den, label in ((30, "a day of ticks"), (120, "a frame (4 days)"), (240 * 30, "all 240 roots over a day")):
    dy = [k for k in range(1, 12) if den % (2 ** k) == 0]
    say(f"period {den} ({label}): dyadic weights 1/2^k exact as shares for k <= {max(dy)}; 1/3 exact: {den % 3 == 0}")
say("by hand: tape periodic with period P => p_{NP}(E) = p_P(E) in Q with denominator dividing P; "
    "an irrational weight is the share of no periodic tape")

Path(__file__).with_name("out.txt").write_text("\n".join(out) + "\n")
