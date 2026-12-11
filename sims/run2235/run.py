"""Run 2235: B80 (the dictionary by a uniqueness theorem) and B81 (a place's shares as its chronons' pooled).

Part 1: sympy checks of the steps of the theorem (the steps themselves are by hand; see lab_notes.md).
Part 2: the 240 roots with the tick (src/python/physics/, standard order), exact fractions.
Small: well under 300 MB, a few seconds.
"""
from __future__ import annotations

import itertools
import random
import sys
from collections import Counter
from fractions import Fraction as Fr

import sympy as sp

sys.path.insert(0, "<local-path>")
from physics.e8 import ROOTS, orbits  # noqa: E402
from physics.tick import bits, tick_matrix, DAY  # noqa: E402

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


# ============================================================ Part 1: B80
say("=" * 70)
say("PART 1  B80: which maps C^2 -> (alpha, omega) are equivariant")
say("=" * 70)

I2 = sp.eye(2)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
SIG = [sx, sy, sz]

x1, y1, x2, y2 = sp.symbols("x1 y1 x2 y2", real=True)
z1, z2 = x1 + sp.I * y1, x2 + sp.I * y2
chi = sp.Matrix([z1, z2])
ar, ai, br, bi = sp.symbols("ar ai br bi", real=True)
a_, b_ = ar + sp.I * ai, br + sp.I * bi
U = sp.Matrix([[a_, -sp.conjugate(b_)], [b_, sp.conjugate(a_)]])
unit_U = {ar: sp.sqrt(1 - ai**2 - br**2 - bi**2)}


def dag(M):
    return M.conjugate().T


def hopf(v):
    return sp.Matrix([sp.expand((dag(v) * s * v)[0]) for s in SIG])


def Rof(M):
    """R(M)_jk = (1/2) tr(sigma_j M sigma_k M^dagger): the turn of the sphere a turn of C^2 makes."""
    return sp.Matrix(3, 3, lambda j, k: sp.expand(sp.Rational(1, 2) * (SIG[j] * M * SIG[k] * dag(M)).trace()))


def zero_mod_unit(e):
    return sp.simplify(sp.expand(e).subs(unit_U)) == 0


# (1) h(U chi) = R(U) h(chi) on SU(2)
h = hopf(chi)
RU = Rof(U)
diff = hopf(U * chi) - RU * h
ok1 = all(zero_mod_unit(d) for d in diff)
say("(1) Hopf h(chi) = chi^dag sigma chi is SU(2)-equivariant, h(U chi) = R(U) h(chi):", ok1)
say("    h =", list(h))
say("    h_3 = |z1|^2 - |z2|^2, |h| = |chi|^2:",
    sp.simplify(h.dot(h) - (x1**2 + y1**2 + x2**2 + y2**2) ** 2) == 0)

# (2) U_chi = [[z1, -conj z2], [z2, conj z1]] maps e1 to chi; U U_chi = U_{U chi}
Uc = sp.Matrix([[z1, -sp.conjugate(z2)], [z2, sp.conjugate(z1)]])
Uchi = U * chi
U_of_Uchi = sp.Matrix([[Uchi[0], -sp.conjugate(Uchi[1])], [Uchi[1], sp.conjugate(Uchi[0])]])
ok2 = all(sp.expand(e) == 0 for e in (U * Uc - U_of_Uchi))
say("(2) U U_chi = U_(U chi) (SU(2) acts simply transitively on S^3; no stabiliser):", ok2)
Rc = Rof(Uc)
col3 = Rc[:, 2]
say("    R(U_chi) e3 = h(chi):", all(sp.expand(e) == 0 for e in (col3 - h)))
w = sp.expand(Rc[:, 0] + sp.I * Rc[:, 1])
say("    R(U_chi)(e1 + i e2) =", [sp.factor(e) for e in w], " (holomorphic of degree 2: turns by e^{2i phi} with the phase)")

# (3) the general SU(2)-equivariant map x_v(chi) = R(U_chi) v, and the phase
phi = sp.symbols("phi", real=True)
v1, v2, v3 = sp.symbols("v1 v2 v3", real=True)
vv = sp.Matrix([v1, v2, v3])
ph = sp.exp(sp.I * phi)
chi_ph = chi * ph
Uc_ph = sp.Matrix([[chi_ph[0], -sp.conjugate(chi_ph[1])], [chi_ph[1], sp.conjugate(chi_ph[0])]])
Rz2 = sp.Matrix([[sp.cos(2 * phi), sp.sin(2 * phi), 0], [-sp.sin(2 * phi), sp.cos(2 * phi), 0], [0, 0, 1]])  # R_3(-2 phi)
d3 = (Rof(Uc_ph) * vv - Rc * Rz2 * vv).applyfunc(lambda e: sp.simplify(sp.expand(sp.expand_complex(e))))
say("(3) x_v(e^{i phi} chi) = R(U_chi) R_3(-2 phi) v for every v:", all(e == 0 for e in d3))
# phase-blind for all phi iff R_3(-2phi) v = v iff v1 = v2 = 0
sol = sp.solve([e for e in (Rz2 * vv - vv).subs(phi, sp.pi / 4)], [v1, v2], dict=True)
say("    phase-blind (R_3(-2 phi) v = v at phi = pi/4) forces:", sol)

# (4) a phase acting on the sphere by ONE rotation P commuting with all of SO(3): P = 1
P = sp.Matrix(3, 3, sp.symbols("p0:9"))
gens = [Rof(sp.Matrix([[sp.cos(sp.pi / 6), -sp.sin(sp.pi / 6)], [sp.sin(sp.pi / 6), sp.cos(sp.pi / 6)]])),
        Rof(sp.Matrix([[sp.exp(sp.I * sp.pi / 5), 0], [0, sp.exp(-sp.I * sp.pi / 5)]]))]
eqs = []
for G in gens:
    G = G.applyfunc(lambda e: sp.nsimplify(sp.simplify(e)))
    eqs += list(P * G - G * P)
solP = sp.solve(eqs, list(P), dict=True)
say("(4) commutant of two generic turns of SO(3):", solP, " -> P = c 1; orthogonal, det 1: P = 1")
# induced action of the phase for v off the axis is not one rotation: two chronons, two different maps
import numpy as np  # noqa: E402


def Rnum(M):
    S = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
    return np.array([[0.5 * np.trace(S[j] @ M @ S[k] @ M.conj().T).real for k in range(3)] for j in range(3)])


def Ucn(c):
    return np.array([[c[0], -np.conj(c[1])], [c[1], np.conj(c[0])]])


rng = np.random.default_rng(2235)
c_a = rng.normal(size=2) + 1j * rng.normal(size=2); c_a /= np.linalg.norm(c_a)
c_b = rng.normal(size=2) + 1j * rng.normal(size=2); c_b /= np.linalg.norm(c_b)
f = 0.4
Rzf = np.array([[np.cos(2 * f), -np.sin(2 * f), 0], [np.sin(2 * f), np.cos(2 * f), 0], [0, 0, 1]])
Ga = Rnum(Ucn(c_a)) @ Rzf @ Rnum(Ucn(c_a)).T
Gb = Rnum(Ucn(c_b)) @ Rzf @ Rnum(Ucn(c_b)).T
say("    v off the axis: the phase's turn of the sphere differs from chronon to chronon, |G_a - G_b| = %.4f" % np.abs(Ga - Gb).max())

# (5) U(2): stabiliser of e1 is diag(1, e^{i psi}); its turn of the sphere is about e3; fixed vectors span(e3)
psi = sp.symbols("psi", real=True)
D = sp.Matrix([[1, 0], [0, sp.exp(sp.I * psi)]])
RD = Rof(D).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
say("(5) R(diag(1, e^{i psi})) =", RD.tolist())
fixed = sp.solve(list((RD * vv - vv).subs(psi, sp.pi / 3)), [v1, v2, v3], dict=True)
say("    vectors fixed by the stabiliser:", fixed, " -> x(e1) = a0 e3, x(chi) = a0 h(chi) on the unit sphere")

# (6) the shares from x = a0 h, t = 1
a0 = sp.symbols("a0", real=True)
on_unit = {x2: sp.sqrt(1 - x1**2 - y1**2 - y2**2)}
alpha = sp.expand((1 - a0 * h[2]) / 2)
n2 = x2**2 + y2**2
alpha_aff = sp.simplify((alpha - ((1 - a0) / 2 + a0 * n2)).subs(on_unit))
say("(6) alpha = (1 - a0 h_3)/2 = (1 - a0)/2 + a0 |z2|^2 on |chi| = 1:", alpha_aff == 0)
say("    min over the sphere: alpha >= 0 for all chi iff |a0| <= 1 (alpha at |z2| = 0 is (1 - a0)/2, at |z2| = 1 is (1 + a0)/2)")
say("    zero amplitude, zero share (alpha = 0 at z2 = 0): a0 =", sp.solve(sp.Eq((1 - a0) / 2, 0), a0))
say("    -> alpha = |z2|^2, omega = |z1|^2 (a0 = -1 swaps the labels: BOT-340)")
say("    the family is CRY-2041's g(x) = a0 x + (1 - a0)/2 on one line; g(0) = 0 gives g = x")

# (7) the degree: the event of two keeps the count
xx, yy, pp = sp.symbols("x y p", positive=True)
for p_ in [sp.Rational(1, 2), 1, sp.Rational(3, 2), 2, 3]:
    jensen = sp.simplify(2 * ((xx + yy) / 2) ** p_ - xx**p_ - yy**p_)
    say("(7) T(x) = x^%s (degree d = %s): 2T((x+y)/2) - T(x) - T(y) =" % (p_, 2 * p_), jensen)
# the general event keeps |a|^2 + |b|^2 (degree 2) for any a, b in C^2
A = sp.Matrix(sp.symbols("A0:4", real=True)); B = sp.Matrix(sp.symbols("B0:4", real=True))
s_ = (A + B) / sp.sqrt(2); d_ = (A - B) / sp.sqrt(2)
say("    |s|^2 + |d|^2 - |a|^2 - |b|^2 =", sp.expand(s_.dot(s_) + d_.dot(d_) - A.dot(A) - B.dot(B)))
say("    orthogonal a = sqrt(x) e1, b = sqrt(y) e2 gives |s|^2 = |d|^2 = (x+y)/2: Jensen's equation for T;")
say("    with T >= 0 (counts) and T(0) = 0 its only solutions are T(x) = c x (by hand; standard)")
# homogeneous degree d with alpha + omega = |chi|^d
dd = sp.symbols("d", positive=True)
r2 = x1**2 + y1**2 + x2**2 + y2**2
alpha_d = r2 ** ((dd - 2) / 2) * n2
say("    degree d, alpha + omega = |chi|^d: alpha = |chi|^(d-2) |z2|^2; alpha/(alpha + omega) =",
    sp.simplify(alpha_d / r2 ** (dd / 2)), " (independent of d)")

# ============================================================ Part 2: B81
say("")
say("=" * 70)
say("PART 2  B81: a place's shares as its chronons' pooled, on the 240 roots with the tick")
say("=" * 70)

G = {r: bits(r) for r in ROOTS}
EQ = {r: (sum(1 for g in G[r] if g == 0), sum(1 for g in G[r] if g != 0)) for r in ROOTS}
alpha_r = {r: Fr(EQ[r][0], DAY) for r in ROOTS}
omega_r = {r: Fr(EQ[r][1], DAY) for r in ROOTS}
cen = Counter(EQ.values())
say("census of (E, Q) over the 240 roots:", sorted(cen.items()))
say("values of the bits:", sorted(Counter(g for r in ROOTS for g in G[r]).items()))


def pooled(crowd):
    """crowd: dict root -> visits in whole days. Returns (alpha_place by counting the place's ticks, sum w alpha_r)."""
    ticks = []
    for r, v in crowd.items():
        ticks += list(G[r]) * v
    a_count = Fr(sum(1 for g in ticks if g == 0), len(ticks))
    tot = sum(crowd.values())
    a_mean = sum(Fr(v, tot) * alpha_r[r] for r, v in crowd.items())
    return a_count, a_mean


def stats(crowd):
    tot = sum(crowd.values())
    w = {r: Fr(v, tot) for r, v in crowd.items()}
    al = sum(w[r] * alpha_r[r] for r in w)
    om = 1 - al
    u = om - al
    u_mean = sum(w[r] * (omega_r[r] - alpha_r[r]) for r in w)
    N_place = al / om if om else None
    Nr = [alpha_r[r] / omega_r[r] for r in w if omega_r[r] != 0]
    N_mean = sum(w[r] * alpha_r[r] / omega_r[r] for r in w) if all(omega_r[r] for r in w) else None
    # event ladder, (A) two independent visitors
    TT_A, TB_A, BB_A = al * al, 2 * al * om, om * om
    # (B) one visitor, two independent phases
    TT_B = sum(w[r] * alpha_r[r] ** 2 for r in w)
    TB_B = sum(w[r] * 2 * alpha_r[r] * omega_r[r] for r in w)
    BB_B = sum(w[r] * omega_r[r] ** 2 for r in w)
    # (C) one visitor, consecutive ticks (t, t+1) round its day
    TT_C = TB_C = BB_C = Fr(0)
    for r in w:
        g = G[r]
        c = Counter((g[t] != 0) + (g[(t + 1) % DAY] != 0) for t in range(DAY))
        TT_C += w[r] * Fr(c[0], DAY); TB_C += w[r] * Fr(c[1], DAY); BB_C += w[r] * Fr(c[2], DAY)

    def clock(TB, BB):  # CRY-662: per-place rate B/L = (TB relative)/(BB relative) = (TB/2)/BB
        return (TB / 2) / BB if BB else None

    return dict(alpha=al, omega=om, u=u, u_mean=u_mean, N_place=N_place, N_mean=N_mean,
                clock_A=clock(TB_A, BB_A), clock_B=clock(TB_B, BB_B), clock_C=clock(TB_C, BB_C))


def show(name, crowd):
    a_count, a_mean = pooled(crowd)
    s = stats(crowd)
    f = lambda x: "None" if x is None else ("%s (%.5f)" % (x, float(x)))
    say("--", name, "| roots", len(crowd), "| visits", sum(crowd.values()))
    say("   alpha by counting the place's ticks = %s ; sum w alpha_r = %s ; equal: %s" % (a_count, a_mean, a_count == a_mean))
    say("   u_place = %s ; mean of u_r = %s ; equal: %s" % (s["u"], s["u_mean"], s["u"] == s["u_mean"]))
    say("   clock alpha/omega =", f(s["N_place"]), "; mean of the chronons' clocks =", f(s["N_mean"]))
    say("   event ladder: (A) independent visitors", f(s["clock_A"]), "| (B) one visitor, free phases",
        f(s["clock_B"]), "| (C) one visitor, consecutive ticks", f(s["clock_C"]))
    return s


say("")
say("(a)-(c) crowds; each tick of the place is one tick of one visitor; visits in whole days")
show("all 240 roots, one day each", {r: 1 for r in ROOTS})
for cls in sorted(cen):
    show("class (E, Q) = %s" % (cls,), {r: 1 for r in ROOTS if EQ[r] == cls})
rings = orbits(tick_matrix())
say("rings of the tick:", Counter(len(x) for x in rings))
rnd = random.Random(2235)
nA = nB = nC = nEq = nU = 0
gapB = []
gapC = []
NT = 300
for k in range(NT):
    roots = rnd.sample(ROOTS, rnd.randint(2, 12))
    roots = [r for r in roots if EQ[r][1] > 0] or [ROOTS[0]]
    crowd = {r: rnd.randint(1, 5) for r in roots}
    a_count, a_mean = pooled(crowd)
    s = stats(crowd)
    nEq += a_count == a_mean
    nU += s["u"] == s["u_mean"]
    if s["omega"]:
        nA += s["clock_A"] == s["N_place"]
        nB += s["clock_B"] == s["N_place"]
        nC += s["clock_C"] == s["N_place"]
        gapB.append(float(s["clock_B"] / s["N_place"] - 1))
        gapC.append(float(s["clock_C"] / s["N_place"] - 1) if s["clock_C"] else float("nan"))
say("")
say("%d random crowds (2 to 12 roots, 1 to 5 days each):" % NT)
say("   counting = pooled mean: %d/%d ; u = mean u_r: %d/%d" % (nEq, NT, nU, NT))
say("   clock from the ladder equals alpha/omega: (A) %d, (B) %d, (C) %d of %d" % (nA, nB, nC, NT))
gB = np.array(gapB); gC = np.array([x for x in gapC if x == x])
say("   relative departure of the clock: (B) median %.4f, range [%.4f, %.4f]; (C) median %.4f, range [%.4f, %.4f]"
    % (np.median(gB), gB.min(), gB.max(), np.median(gC), gC.min(), gC.max()))

# (b) Born's side: the crowd's density matrix from the dictionary's chronons, exact with symbolic phases
say("")
say("(b) Born: chi_r = (sqrt(omega_r) e^{i b_r}, sqrt(alpha_r) e^{i a_r}); rho = sum w_r chi_r chi_r^dagger")
crowd = {r: 1 for r in rnd.sample([r for r in ROOTS], 6)}
tot = sum(crowd.values())
rho = sp.zeros(2, 2)
for j, r in enumerate(crowd):
    aa, bb = sp.symbols("a%d b%d" % (j, j), real=True)
    c = sp.Matrix([sp.sqrt(sp.Rational(omega_r[r].numerator, omega_r[r].denominator)) * sp.exp(sp.I * bb),
                   sp.sqrt(sp.Rational(alpha_r[r].numerator, alpha_r[r].denominator)) * sp.exp(sp.I * aa)])
    rho += sp.Rational(crowd[r], tot) * c * dag(c)
rho = rho.applyfunc(sp.simplify)
al_pool = sum(Fr(crowd[r], tot) * alpha_r[r] for r in crowd)
say("   crowd of 6 roots, (E,Q):", [EQ[r] for r in crowd])
say("   rho_22 (Born's chance of the alpha line, every phase) =", rho[1, 1], "; place's alpha by counting =", al_pool,
    "; equal:", sp.simplify(rho[1, 1] - sp.Rational(al_pool.numerator, al_pool.denominator)) == 0)
say("   rho_11 =", rho[0, 0], "; tr rho =", sp.simplify(rho.trace()))
say("   Bloch z of the crowd = rho_11 - rho_22 = u_place; the off-diagonal rho_12 depends on the phases (not a count)")

# (d) simultaneous visitors, one bit for the place
say("")
say("(d) all visitors present at once, one bit for the place each tick")
for k in (2, 3, 5, 8):
    dev_or = []; dev_sum = []
    for _ in range(200):
        roots = rnd.sample(ROOTS, k)
        al = sum(alpha_r[r] for r in roots) / k
        a_or = Fr(sum(1 for t in range(DAY) if all(G[r][t] == 0 for r in roots)), DAY)
        a_sum = Fr(sum(1 for t in range(DAY) if sum(G[r][t] for r in roots) == 0), DAY)
        dev_or.append(float(a_or - al)); dev_sum.append(float(a_sum - al))
    say("   k = %d: alpha(OR) - mean alpha: mean %.4f, exact in %d/200; alpha(sum of bits = 0) - mean alpha: mean %.4f, exact in %d/200"
        % (k, np.mean(dev_or), sum(1 for x in dev_or if x == 0), np.mean(dev_sum), sum(1 for x in dev_sum if x == 0)))
say("   all 240 at once: alpha(OR) =", Fr(sum(1 for t in range(DAY) if all(G[r][t] == 0 for r in ROOTS)), DAY),
    "; alpha(sum = 0) =", Fr(sum(1 for t in range(DAY) if sum(G[r][t] for r in ROOTS) == 0), DAY),
    "; pooled =", sum(alpha_r.values()) / 240)

# (e) partial days
say("")
say("(e) a visit of l ticks from phase s: E_r(s, l) - l alpha_r")
worst = Fr(0); worst_at = None
mean_ok = True
for r in ROOTS:
    g = G[r]
    for l in range(1, DAY + 1):
        devs = []
        for s0 in range(DAY):
            E = sum(1 for t in range(s0, s0 + l) if g[t % DAY] == 0)
            dv = E - l * alpha_r[r]
            devs.append(dv)
            if abs(dv) > abs(worst):
                worst, worst_at = dv, (EQ[r], s0, l)
        if sum(devs) != 0:
            mean_ok = False
say("   largest |departure| in empty ticks over all roots, phases, lengths:", worst, "at (class, s, l) =", worst_at)
say("   mean over the 30 phases is exactly 0 for every root and length:", mean_ok)

with open("<local-path>", "w") as fh:
    fh.write("\n".join(out) + "\n")
