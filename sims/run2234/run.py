"""Run 2234: which one-branch phases can the far chronon apply, and is a share's blindness to the phase
(Born's put-in (iv)) derived from the reading rules (ii) and the continuum (iii)?

A  the arithmetic: modulus-one elements of a CM field with denominators only at conjugation-stable primes are
   roots of unity; where 2 is stable and where it splits into a conjugate pair (cyclotomic test)
B  the tick's normaliser (480) and the half turns inside W(E8): which act C-linearly on a chronon, their phases
C  chronon gates of order 8, 20, 24 (with P3's event H and the half turn m): BFS for diagonal elements, by family
D  the meeting with an ancilla and a reading (CRY-2035): every one-line phase u in U_1(Q(zeta8)), exact
E  envariance of the phase on Schmidt states, exact; the four-line case of CRY-2041
"""
from __future__ import annotations

import itertools
import sys
from math import gcd, isqrt
from pathlib import Path

import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from physics.e8 import ROOTS, CARTAN, I8, THETA  # noqa: E402
from physics.tick import tick_matrix, DAY  # noqa: E402

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)


def save():
    Path(__file__).with_name("out.txt").write_text("\n".join(out) + "\n")


x = sp.Symbol("x")

# ================================================================== A
say("== A. Modulus-one elements and the primes above 2 ==")
say("  Claim (by hand): L a CM field, u in O_L[1/S] with u conj(u) = 1. If every prime P in S has conj(P) = P,")
say("  then v_P(u) = v_P(conj u) = -v_P(u) = 0, so u is a unit; conjugation is central in Gal for abelian L,")
say("  so |sigma(u)| = 1 at every place and u is a root of unity (Kronecker). Hence the diagonal elements of any")
say("  group of 2x2 turns with entries in O_L[1/2] have root-of-unity entries when the primes above 2 are stable.")
say("  Test for Q(zeta_n): the primes above 2 are conj-stable iff -1 lies in <2> mod n', n' the odd part of n.")
for n, fld in ((8, "Q(zeta8): sqrt2, i  (Clifford+T)"), (24, "Q(zeta24): sqrt2, sqrt3, i (order 24)"),
               (20, "Q(zeta20) > Q(i, sqrt5) (icosians)"), (40, "Q(zeta40) > Q(zeta8, sqrt5) (orders 8, 20)"),
               (60, "Q(zeta60) > Q(i, sqrt3, sqrt5) (orders 24, 20)"),
               (120, "Q(zeta120) > Q(zeta24, sqrt5) (orders 8, 20, 24)")):
    npr = n
    while npr % 2 == 0:
        npr //= 2
    if npr == 1:
        H2 = {0}
        stable = True
    else:
        H2 = {pow(2, j, npr) for j in range(npr)}
        stable = (npr - 1) in H2
    fac = sp.factor_list(sp.cyclotomic_poly(n, x), modulus=2)[1]
    say(f"  n = {n:3d} {fld:45s}: Phi_n mod 2 = {len(fac)} distinct factor(s) "
        f"(degrees {sorted(set(sp.degree(f, x) for f, _ in fac))}, multiplicity {fac[0][1]}); "
        f"<2> mod {npr} = {sorted(H2)}; conj-stable: {stable}")
# witness in Q(sqrt -15) inside Q(zeta24, sqrt5)
s15 = sp.sqrt(-15)
u15 = (-7 + s15) / 8
say("  witness u = (-7 + sqrt(-15))/8 = ((1 + sqrt-15)/2)/((1 - sqrt-15)/2), in Q(sqrt -15) < Q(zeta24, sqrt5):")
say("    |u|^2 =", sp.simplify(u15 * sp.conjugate(u15)), "; minimal polynomial", sp.minimal_polynomial(u15, x),
    "(not monic over Z: not a root of unity); cos =", sp.Rational(-7, 8), "; denominator 8 = 2^3")
u3 = (1 + sp.I * sp.sqrt(2)) / (1 - sp.I * sp.sqrt(2))
say("  u3 = (1 + i sqrt2)/(1 - i sqrt2) =", sp.nsimplify(sp.simplify(u3)), "; |u3|^2 =",
    sp.simplify(u3 * sp.conjugate(u3)), "; minimal polynomial", sp.minimal_polynomial(u3, x),
    "; cos = -1/3 (the tetrahedral angle), not a root of unity: <u3> is dense in U(1)")
save()

# ================================================================== B
say("\n== B. The tick's normaliser and the half turns in W(E8), on a chronon ==")
C = sp.Matrix(CARTAN.tolist())
ROOTSET = set(ROOTS)
RA = np.array(ROOTS, dtype=np.int64)


def preserves_roots_int(M):
    img = (M @ RA.T).T
    return all(tuple(int(v) for v in r) in ROOTSET for r in img)


def sym_to_np(M):
    return np.array([[int(v) for v in M.row(i)] for i in range(8)], dtype=np.int64)


W = tick_matrix()
Wpows = [np.linalg.matrix_power(W, t) for t in range(DAY)]
cyc = None
for r in ROOTS:
    B = sp.Matrix.hstack(*[sp.Matrix((Wpows[t] @ np.array(r)).tolist()) for t in range(8)])
    if B.det() != 0:
        Bmat = B
        break
Binv = Bmat.inv()
Nel = {}
for kk in [k for k in range(1, DAY) if gcd(k, DAY) == 1]:
    for rp in ROOTS:
        Gk = sp.Matrix.hstack(*[sp.Matrix((Wpows[(kk * t) % DAY] @ np.array(rp)).tolist()) for t in range(8)]) * Binv
        if not all(v.is_integer for v in Gk):
            continue
        Gn = sym_to_np(Gk)
        if (Gn @ W == Wpows[kk] @ Gn).all() and preserves_roots_int(Gn):
            Nel[Gn.tobytes()] = Gn
say(f"  |N(<W>)| = {len(Nel)}")
# eigenvalue orders via cyclotomic factors of the char polys
orders = set()
for g in Nel.values():
    cp = sp.Matrix(g.tolist()).charpoly(x).as_expr()
    for f, _ in sp.factor_list(cp)[1]:
        for nn in range(1, 61):
            if sp.expand(sp.cyclotomic_poly(nn, x) - f) == 0:
                orders.add(nn)
                break
        else:
            orders.add(("non-cyclotomic", str(f)))
say("  orders of the eigenvalues of all 480 elements:", sorted(o for o in orders if isinstance(o, int)),
    "; non-cyclotomic factors:", [o for o in orders if not isinstance(o, int)])
say("  so every phase any of them shows on any invariant line lies in mu_60 (lcm), a finite group")

# even frame of D8 inside E8 (as run 2215)
alph = [sp.Matrix(I8[k].tolist()) for k in range(8)]
th = sp.Matrix(list(THETA))
e = [None] * 8
e[6] = (alph[2] + alph[1]) / 2
e[7] = (alph[1] - alph[2]) / 2
e[5] = e[6] + alph[3]
e[4] = e[5] + alph[4]
e[3] = e[4] + alph[5]
e[2] = e[3] + alph[6]
e[1] = e[2] + alph[7]
e[0] = e[1] - th
Emat = sp.Matrix.hstack(*e)
P = (C * Emat).T
Pinv = P.inv()
assert sp.Matrix(8, 8, lambda i, j: (e[i].T * C * e[j])[0]) == sp.eye(8)


def qmul(p, q):
    p0, p1, p2, p3 = p
    r0, r1, r2, r3 = q
    return (p0 * r0 - p1 * r1 - p2 * r2 - p3 * r3, p0 * r1 + p1 * r0 + p2 * r3 - p3 * r2,
            p0 * r2 - p1 * r3 + p2 * r0 + p3 * r1, p0 * r3 + p1 * r2 - p2 * r1 + p3 * r0)


def left_mat(u):
    return sp.Matrix.hstack(*[sp.Matrix(qmul(u, b)) for b in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))])


def right_mat(u):
    return sp.Matrix.hstack(*[sp.Matrix(qmul(b, u)) for b in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))])


Ri = right_mat((0, 1, 0, 0))   # the chronon's complex structure: psi = (z1, conj z2) with chi = z1 + z2 j (CRY-1990)
Li = left_mat((0, 1, 0, 0))


def psi_matrix(B4):
    """C-linear (commutes with R_i) real 4x4 on (a, b, c, d) -> 2x2 complex on psi = (a + ib, c - id)."""
    # basis of psi: e1 = (1,0) <-> quaternion 1, e2 = (0,1) <-> j (z2 = 1 -> conj z2 = 1)
    v1 = B4 * sp.Matrix([1, 0, 0, 0])
    v2 = B4 * sp.Matrix([0, 0, 1, 0])
    col = lambda v: [v[0] + sp.I * v[1], v[2] - sp.I * v[3]]
    return sp.Matrix([col(v1), col(v2)]).T


def chronon_action(Mroot):
    L = P * sp.Matrix(Mroot.tolist()) * Pinv
    res = []
    for h, (lo, hi) in enumerate(((0, 4), (4, 8))):
        other = [i for i in range(8) if not lo <= i < hi]
        if any(L[i, j] != 0 for i in other for j in range(lo, hi)):
            continue
        B4 = L[lo:hi, lo:hi]
        if B4 * Ri != Ri * B4:
            continue
        res.append((h + 1, psi_matrix(B4)))
    return res


cl, diag_ph = 0, []
for g in Nel.values():
    for h, U in chronon_action(g):
        cl += 1
        if U[0, 1] == 0 and U[1, 0] == 0:
            diag_ph.append((h, sp.nsimplify(U[0, 0]), sp.nsimplify(U[1, 1])))
say(f"  N(<W>) elements that keep a quaternion half and act C-linearly on its chronon: {cl} (half, element) cases")
say("  diagonal ones (phases on the two branches):", sorted(set((h, str(a), str(b)) for h, a, b in diag_ph)))
# half turns: Hurwitz units, left, on half 1, in W(E8)
hur = []
for idx in range(4):
    for sg in (1, -1):
        u = [0, 0, 0, 0]
        u[idx] = sg
        hur.append(tuple(sp.Integer(v) for v in u))
for sg in itertools.product((1, -1), repeat=4):
    hur.append(tuple(sp.Rational(s, 2) for s in sg))
halfturn = []
for u in hur:
    Lm = sp.eye(8)
    Lm[0:4, 0:4] = left_mat(u)
    M = Pinv * Lm * P
    if all(v.is_integer for v in M) and preserves_roots_int(sym_to_np(M)):
        U = psi_matrix(left_mat(u))
        halfturn.append((u, U))
say(f"  left Hurwitz turns on half 1 lying in W(E8): {len(halfturn)} (Q8, as run 2215)")
for u, U in halfturn:
    d = U[0, 1] == 0 and U[1, 0] == 0
    say(f"    u = {tuple(str(v) for v in u)}: psi-matrix {U.tolist()}{'  diagonal' if d else ''}")
say("  diagonal half turns: +-1, +-diag(i, -i): relative phase -1 only; with the chronon's own scalar i (R_i)")
say("  the one-branch phases are {1, -1}: a finite group (with i: mu_4 on a branch).")
save()

# ================================================================== C
say("\n== C. Chronon gates of order 8, 20, 24 with H and m: diagonal elements of the generated groups (digits) ==")
z8 = np.exp(1j * np.pi / 4)
phi = (1 + 5 ** 0.5) / 2


def Lq(a, b, c, d):
    w1, w2 = a + 1j * b, c + 1j * d
    return np.array([[w1, -w2], [np.conj(w2), np.conj(w1)]])


Hn = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
Tn = np.diag([1, z8])
mn = Lq(0, 0, 1, 0)
q = (phi / 2, 1 / (2 * phi), 0.5, 0.0)           # icosian of order 10
Q2 = Lq(*q) @ Lq(*q)
Q20 = 1j * Q2                                    # CRY-2040's w = L_{q^2} R_i, order 20
c15, s15n = np.cos(np.pi / 12), np.sin(np.pi / 12)
R24 = Lq(c15, 0, s15n, 0)                         # order 24 in SU(2), entries (sqrt6 +- sqrt2)/4
R24h = Lq(c15, s15n / 3 ** 0.5, s15n / 3 ** 0.5, s15n / 3 ** 0.5)  # order 24 about the Hurwitz axis
for nm, g, nn in (("T", Tn, 8), ("Q20", Q20, 20), ("R24", R24, 24), ("R24h", R24h, 24)):
    p = np.eye(2)
    for t in range(1, 200):
        p = p @ g
        if np.allclose(p, np.eye(2), atol=1e-12):
            break
    say(f"  order of {nm}: {t} (expected {nn})")


def bfs(gens, cap, label):
    key = lambda M: tuple(np.round(np.concatenate([M.real.ravel(), M.imag.ravel()]), 9))
    seen = {key(np.eye(2)): None}
    frontier = [np.eye(2, dtype=complex)]
    words = {key(np.eye(2)): ""}
    depth = 0
    diag = {}
    while frontier and len(seen) < cap:
        depth += 1
        new = []
        for M in frontier:
            wM = words[key(M)]
            for gi, g in enumerate(gens):
                N = g @ M
                k = key(N)
                if k in seen:
                    continue
                seen[k] = None
                words[k] = wM + str(gi)
                new.append(N)
                if abs(N[0, 1]) < 1e-9 and abs(N[1, 0]) < 1e-9:
                    rel = N[0, 0] / N[1, 1]
                    ang = np.angle(rel) / (2 * np.pi)
                    diag[k] = (rel, ang, words[k])
                if len(seen) >= cap:
                    break
            if len(seen) >= cap:
                break
        frontier = new
    rou = {}
    non = []
    for k, (rel, ang, w) in diag.items():
        for den in range(1, 241):
            if abs(ang * den - round(ang * den)) < 1e-7:
                rou.setdefault(den, 0)
                rou[den] += 1
                break
        else:
            non.append((rel, ang, w))
    say(f"  {label}: {len(seen)} elements to depth {depth}; diagonal {len(diag)}; relative phases that are roots of "
        f"unity, by order: {dict(sorted(rou.items()))}; NOT a root of unity of order <= 240: {len(non)}")
    return non


FAMGATES = {}
fam = [
    ("Clifford+T {H, T}", [Hn, Tn]),
    ("{H, T, m, R24} (sqrt2, sqrt3)", [Hn, Tn, mn, R24]),
    ("{H, T, m, Q20} (sqrt2, sqrt5)", [Hn, Tn, mn, Q20]),
    ("{H, m, R24, Q20} (sqrt3, sqrt5)", [Hn, mn, R24, Q20]),
    ("{H, T, m, R24, Q20} (all)", [Hn, Tn, mn, R24, Q20]),
    ("{H, T, m, R24h, Q20} (all, Hurwitz axis)", [Hn, Tn, mn, R24h, Q20]),
    ("{H, T, m, R24h} (sqrt2, sqrt3, Hurwitz axis)", [Hn, Tn, mn, R24h]),
    ("{H, m, R24h} (Hurwitz axis, no eighth turn)", [Hn, mn, R24h]),
    ("{H, m, R24h, Q20} (sqrt3 Hurwitz, sqrt5)", [Hn, mn, R24h, Q20]),
]
nonroot = {}
for label, gens in fam:
    FAMGATES[label] = gens
    nonroot[label] = bfs(gens, 120_000, label)
    save()
for label, lst in nonroot.items():
    for rel, ang, w in lst[:3]:
        say(f"    {label}: word {w} (gate indices), relative phase {rel:.12f}, angle/2pi = {ang:.12f}")
save()

# ================================================================== D
say("\n== D. One-line phases by a meeting with an ancilla and a reading (CRY-2035's construction), exact ==")
z = (1 + sp.I) / sp.sqrt(2)
r2 = sp.sqrt(2)


def zelt(a, b, c, d):
    return a + b * z + c * z**2 + d * z**3


A_, B_, C_, D_ = sp.symbols("A B C D", integer=True)
nrm = sp.expand(sp.simplify(sp.expand(zelt(A_, B_, C_, D_) * sp.conjugate(zelt(A_, B_, C_, D_)))))
nrm = sp.expand(sp.nsimplify(nrm.rewrite(sp.sqrt)))
say("  N(a + b z + c z^2 + d z^3) to Q(sqrt2) =", nrm)
pA = A_**2 + B_**2 + C_**2 + D_**2
pB = A_ * B_ + B_ * C_ + C_ * D_ - A_ * D_
chk = sp.simplify(sp.expand(zelt(A_, B_, C_, D_) * sp.conjugate(zelt(A_, B_, C_, D_))) - (pA + pB * r2))
say("  check of the closed form A + B sqrt2:", sp.expand(chk) == 0)
say("    = A + B sqrt2 with A =", pA, ", B =", pB)
fA = sp.lambdify((A_, B_, C_, D_), pA, "numpy")
fB = sp.lambdify((A_, B_, C_, D_), pB, "numpy")


def find_norm(T0, T1):
    """n' in Z[zeta8] with N(n') = T0 + T1 sqrt2 (T totally positive)."""
    R = isqrt(T0) + 1
    rng = np.arange(-R, R + 1)
    bb, cc, dd = np.meshgrid(rng, rng, rng, indexing="ij")
    for a in range(0, R + 1):
        Av = fA(a, bb, cc, dd)
        Bv = fB(a, bb, cc, dd)
        hit = np.argwhere((Av == T0) & (Bv == T1))
        if len(hit):
            i, j, k = hit[0]
            return (a, int(rng[i]), int(rng[j]), int(rng[k]))
    return None


def rus_phase(zz, name, dimB=2):
    """one-line phase u = zz / conj(zz) on the far side B (dimension dimB) by a meeting with E and a reading."""
    u = sp.simplify(zz / sp.conjugate(zz))
    cval = sp.nsimplify(sp.expand(sp.simplify(zz * sp.conjugate(zz))))
    for k in range(1, 16):
        T = sp.expand(2**k - cval**2)
        T0, T1 = int(T.subs(r2, 0)), int(sp.expand((T - T.subs(r2, 0)) / r2))
        if T0 - abs(T1) * 1.4142135623731 <= 0:
            continue
        if T0 > 3000:
            break
        nn = find_norm(T0, T1)
        if nn is None:
            continue
        n_ = zelt(*nn) / r2**k
        V = sp.diag(*([u] + [1] * (dimB - 1)))
        M = (cval / r2**k) * V
        Id = sp.eye(dimB)
        Wm = sp.Matrix(sp.BlockMatrix([[M, -sp.conjugate(n_) * Id], [n_ * Id, M.H]]))
        unit = sp.simplify(sp.expand(Wm * Wm.H - sp.eye(2 * dimB)))
        ok = all(sp.simplify(v) == 0 for v in unit)
        p = sp.nsimplify(cval**2 / 2**k)
        say(f"  {name}: u = {sp.nsimplify(sp.expand(u))}, cos = {sp.nsimplify(sp.simplify(sp.re(sp.expand(u))))}; "
            f"c = N(z) = {cval}; k = {k}: 2^k - c^2 = {T0} + {T1} sqrt2 = N({nn}); W ({2*dimB}x{2*dimB}) unitary "
            f"exactly: {ok}; success chance per meeting c^2/2^k = {p} = {float(p):.4f}")
        return u, cval, k, n_, Wm, ok
    say(f"  {name}: no k <= 15 with T0 <= 600 found (search bound, not absence)")
    return None


i2 = sp.I * r2
cases = [
    (1 + i2, "p = 3, pi = 1 + i sqrt2"),
    (2 + sp.I, "p = 5, 2 + i"),
    (3 + i2, "p = 11, 3 + i sqrt2"),
    (1 + 4 * sp.I, "p = 17, 1 + 4i"),
    (1 + 2 * z, "z = 1 + 2 zeta8 (c irrational)"),
]
rus = {}
for zz, name in cases:
    rus[name] = rus_phase(zz, name)
    save()
r4 = rus_phase(1 + i2, "p = 3 on a four-line B (two chronons; CRY-2041's pair)", dimB=4)
save()

# ================================================================== E
say("\n== E. Envariance of the phase, exact ==")
th0, th1, f0, f1 = sp.symbols("theta0 theta1 f0 f1", real=True)
xa = sp.Symbol("x_a", positive=True)
Psi = sp.Matrix([sp.sqrt(xa) * sp.exp(sp.I * th0), 0, 0, sp.sqrt(1 - xa) * sp.exp(sp.I * th1)])  # |00>, |01>, |10>, |11>
D = sp.diag(sp.exp(sp.I * f0), sp.exp(sp.I * f1))
lhs = sp.kronecker_product(D, sp.eye(2)) * Psi
rhs = sp.kronecker_product(sp.eye(2), D) * Psi
say("  (D x 1) Psi = (1 x D) Psi for every diagonal D on a Schmidt state:", sp.simplify(lhs - rhs) == sp.zeros(4, 1))
# four lines with a four-line record
ph = sp.symbols("g0:4", real=True)
xs = sp.symbols("y0:4", positive=True)
Psi4 = sp.zeros(16, 1)
for kk in range(4):
    Psi4[kk * 4 + kk] = sp.sqrt(xs[kk])
D4 = sp.diag(*[sp.exp(sp.I * g) for g in ph])
say("  four lines (CRY-2041's pair) with a four-line record: identity holds:",
    sp.simplify(sp.kronecker_product(D4, sp.eye(4)) * Psi4 - sp.kronecker_product(sp.eye(4), D4) * Psi4) == sp.zeros(16, 1))
# rho_A of the two states
rho = lambda v: sp.Matrix(2, 2, lambda i, j: sum(v[2 * i + b] * sp.conjugate(v[2 * j + b]) for b in range(2)))
say("  rho_A(Psi) =", sp.simplify(rho(Psi)).tolist(), " (blind to theta0, theta1 by construction)")
# CRY-2034's example joined by D's meeting
psi = sp.Matrix([(1 - i2) / 2, 0, 0, sp.Rational(1, 2)])
psi_p = sp.Matrix([(1 + i2) / 2, 0, 0, sp.Rational(1, 2)])
u, cval, k, n_, Wm, ok = rus["p = 3, pi = 1 + i sqrt2"]
# state A (x) E (x) B with E in |0>; W acts on E (x) B (basis e0b0, e0b1, e1b0, e1b1)
full = sp.zeros(8, 1)
for a_ in range(2):
    for b_ in range(2):
        full[a_ * 4 + 0 * 2 + b_] = psi[a_ * 2 + b_]
Wfull = sp.kronecker_product(sp.eye(2), Wm)
after = sp.expand(Wfull * full)
br0 = sp.Matrix([after[a_ * 4 + 0 * 2 + b_] for a_ in range(2) for b_ in range(2)])
br1 = sp.Matrix([after[a_ * 4 + 1 * 2 + b_] for a_ in range(2) for b_ in range(2)])
p0 = sp.nsimplify(sp.simplify(sp.expand(sum(v * sp.conjugate(v) for v in br0))))
say(f"  CRY-2034's pair psi = ((1 - i sqrt2)/2)|00> + (1/2)|11> against psi' = ((1 + i sqrt2)/2)|00> + (1/2)|11>:")
say(f"    the unique far joiner diag(u3, 1) has denominator 3: not in Clifford+T (entries outside Z[zeta8, 1/2]);")
say(f"    a turn g_A x g_B joining them needs g_A diagonal (rho_A = diag(3/4, 1/4) nondegenerate), so a ratio in mu_8")
say(f"    meeting with E, reading E: chance of E = 0 is {p0}; branch 0 / sqrt(p) = psi':",
    sp.simplify(br0 / sp.sqrt(p0) - psi_p) == sp.zeros(4, 1),
    "; branch 1 proportional to psi:", sp.simplify(br1[0] * psi[3] - br1[3] * psi[0]) == 0)
# chance independent of the state: for a generic pair state
g = sp.symbols("c0:4")
gen = sp.Matrix(g)
fullg = sp.zeros(8, 1)
for a_ in range(2):
    for b_ in range(2):
        fullg[a_ * 4 + b_] = gen[a_ * 2 + b_]
afterg = Wfull * fullg
pg = sp.simplify(sp.expand(sum(afterg[a_ * 4 + b_] * sp.conjugate(afterg[a_ * 4 + b_]) for a_ in range(2) for b_ in range(2))
                            - p0 * sum(v * sp.conjugate(v) for v in gen)))
say("    chance of E = 0 minus p |state|^2, generic state:", pg, " (the reading writes nothing of the pair)")
rhoA0 = sp.simplify(rho([br0[0], br0[1], br0[2], br0[3]]) / p0 - rho(psi))
say("    rho_A of the success branch equals rho_A(psi):", rhoA0 == sp.zeros(2, 2))
say("  Z0L by hand (CRY-2035): p_A(psi) = (1 - p) p_A(psi) + p p_A(psi'), p = 9/64 > 0, so p_A(psi') = p_A(psi).")
save()

# ================================================================== F
say("\n== F. Exact check of the irrational phases found in C ==")
ph_ = (1 + sp.sqrt(5)) / 2
c15e, s15e = (sp.sqrt(6) + sp.sqrt(2)) / 4, (sp.sqrt(6) - sp.sqrt(2)) / 4


def Lqe(a, b, c, d):
    w1, w2 = a + sp.I * b, c + sp.I * d
    return sp.Matrix([[w1, -w2], [sp.conjugate(w2), sp.conjugate(w1)]])


qe = Lqe(ph_ / 2, 1 / (2 * ph_), sp.Rational(1, 2), 0)
EX = {"H": sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2), "T": sp.diag(1, z), "m": Lqe(0, 0, 1, 0),
      "Q20": sp.I * qe * qe, "R24": Lqe(c15e, 0, s15e, 0),
      "R24h": Lqe(c15e, s15e / sp.sqrt(3), s15e / sp.sqrt(3), s15e / sp.sqrt(3))}
NAMES = {"{H, T, m, R24h, Q20} (all, Hurwitz axis)": ["H", "T", "m", "R24h", "Q20"],
         "{H, T, m, R24h} (sqrt2, sqrt3, Hurwitz axis)": ["H", "T", "m", "R24h"],
         "{H, m, R24h} (Hurwitz axis, no eighth turn)": ["H", "m", "R24h"],
         "{H, m, R24h, Q20} (sqrt3 Hurwitz, sqrt5)": ["H", "m", "R24h", "Q20"]}
for label, lst in nonroot.items():
    if not lst or label not in NAMES:
        continue
    # shortest word
    rel, ang, w = min(lst, key=lambda t: len(t[2]))
    Mx = sp.eye(2)
    for ch in w:
        Mx = EX[NAMES[label][int(ch)]] * Mx
    Mx = Mx.applyfunc(lambda v: sp.nsimplify(sp.radsimp(sp.expand(v))))
    off = [sp.simplify(Mx[0, 1]), sp.simplify(Mx[1, 0])]
    relx = sp.radsimp(sp.simplify(Mx[0, 0] / Mx[1, 1]))
    mp = sp.minimal_polynomial(relx, x)
    say(f"  {label}: word {' '.join(NAMES[label][int(ch)] for ch in reversed(w))} (rightmost first); "
        f"exact off-diagonal {off}; diag ({sp.simplify(Mx[0, 0])}, {sp.simplify(Mx[1, 1])}); relative phase {relx}; "
        f"minimal polynomial {mp}; root of unity: {sp.Poly(mp, x).LC() == 1 and all(abs(cc) <= 2 for cc in sp.Poly(mp, x).all_coeffs())}")
    save()
