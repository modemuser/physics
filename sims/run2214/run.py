"""Run 2214: Z2 of run 2212 ("a far turn changes nothing here") from the tensor product, the cone and QUA-089.

Exact throughout: sympy for symbolic identities; Gaussian integers (Python ints in numpy object arrays) for the
walk, every matrix scaled by a power of 5 so that all entries are Gaussian integers, scales tracked by hand.
"""
import itertools
import numpy as np
import sympy as sp

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


# ---------------------------------------------------------------------------------------------------------------
say("== A. Partial trace over B is blind to any far turn (symbolic, exact)")
w, x, y, z = sp.symbols("w x y z", real=True)
Uq = sp.Matrix([[w + sp.I * x, y + sp.I * z], [-y + sp.I * z, w - sp.I * x]])  # a unit quaternion as SU(2)


def ptrace_B(rho, dA, dB):
    return sp.Matrix(dA, dA, lambda i, j: sum(rho[i * dB + b, j * dB + b] for b in range(dB)))


def ptrace_A(rho, dA, dB):
    return sp.Matrix(dB, dB, lambda i, j: sum(rho[a * dB + i, a * dB + j] for a in range(dA)))


# generic Hermitian rho on C^2 x C^2: 16 real symbols
r = sp.symbols("r0:16", real=True)
rho = sp.zeros(4, 4)
k = 0
for i in range(4):
    rho[i, i] = r[k]; k += 1
for i in range(4):
    for j in range(i + 1, 4):
        rho[i, j] = r[k] + sp.I * r[k + 1]
        rho[j, i] = r[k] - sp.I * r[k + 1]
        k += 2
K1 = sp.kronecker_product(sp.eye(2), Uq)
res = ptrace_B(K1 * rho * K1.H, 2, 2) - ptrace_B(rho, 2, 2)
res = res.applyfunc(lambda e: sp.factor(sp.expand(e)))
norm = w**2 + x**2 + y**2 + z**2
res_on_sphere = res.applyfunc(lambda e: sp.simplify(sp.expand(e).subs(w**2, 1 - x**2 - y**2 - z**2)))
say("2 x 2, U = unit quaternion (w, x, y, z), rho generic Hermitian (16 symbols):")
say("  tr_B[(1 x U) rho (1 x U)^+] - tr_B rho, on |q| = 1:", res_on_sphere.tolist())
say("  off the sphere every entry is (|q|^2 - 1) times tr_B rho entry:",
    all(sp.simplify(res[i, j] - (norm - 1) * ptrace_B(rho, 2, 2)[i, j]) == 0 for i in range(2) for j in range(2)))

# 2 x 3 with a fully generic 3 x 3 matrix V on B: residual is sum rho_(i b')(j b'') (V^+V - 1)_(b'' b')
v = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"v{i}{j}"))
p = sp.Matrix(6, 6, lambda i, j: sp.Symbol(f"p{i}{j}"))
K2 = sp.kronecker_product(sp.eye(2), v)
lhs = ptrace_B(K2 * p * K2.H, 2, 3)
G = v.H * v
rhs = sp.Matrix(2, 2, lambda i, j: sum(p[i * 3 + b1, j * 3 + b2] * G[b2, b1] for b1 in range(3) for b2 in range(3)))
say("2 x 3, V generic 3 x 3 (18 complex symbols), rho generic 6 x 6:")
say("  tr_B[(1 x V) rho (1 x V)^+] = sum_{b',b''} rho_(i b')(j b'') (V^+ V)_(b'' b'):",
    all(sp.expand(lhs[i, j] - rhs[i, j]) == 0 for i in range(2) for j in range(2)))
say("  so it equals tr_B rho for EVERY rho iff V^+ V = 1 (take rho = |i b'><j b''|): far turn <=> unitary.")

# non-selective far reading: Kraus operators K_k on B with sum K_k^+ K_k = 1
P0 = sp.Matrix([[1, 0], [0, 0]]); P1 = sp.Matrix([[0, 0], [0, 1]])
Pa = [Uq * P * Uq.H for P in (P0, P1)]  # a reading of B in the basis turned by U
mix = sp.zeros(4, 4)
for P in Pa:
    KP = sp.kronecker_product(sp.eye(2), P)
    mix += KP * rho * KP.H
resm = (ptrace_B(mix, 2, 2) - ptrace_B(rho, 2, 2)).applyfunc(
    lambda e: sp.simplify(sp.expand(e).subs(w**2, 1 - x**2 - y**2 - z**2)))
say("non-selective far reading in any basis (projectors U P U^+), outcome not kept:", resm.tolist())

# ---------------------------------------------------------------------------------------------------------------
say("")
say("== B. Real against complex composition (CRY-098 is over the reals; the one i, CRY-857)")
# two chronons as real 4-vectors (quaternions), joint space R^4 x R^4 (real tensor product)
a_ = sp.symbols("a0:4", real=True); b_ = sp.symbols("b0:4", real=True)


def Lmat(q):  # left multiplication by quaternion q = (q0, q1, q2, q3) on R^4
    q0, q1, q2, q3 = q
    return sp.Matrix([[q0, -q1, -q2, -q3], [q1, q0, -q3, q2], [q2, q3, q0, -q1], [q3, -q2, q1, q0]])


psi = sp.Matrix(sp.symbols("s0:16", real=True))
rho_r = psi * psi.T
for name, O in [("left turn by a unit quaternion", Lmat((w, x, y, z))),
                ("quaternion conjugation diag(1,-1,-1,-1) (a reflection, not a turn)", sp.diag(1, -1, -1, -1))]:
    KO = sp.kronecker_product(sp.eye(4), O)
    d = (ptrace_B(KO * rho_r * KO.T, 4, 4) - ptrace_B(rho_r, 4, 4)).applyfunc(
        lambda e: sp.expand(sp.expand(e).subs(w**2, 1 - x**2 - y**2 - z**2)))
    say(f"  real R^4 x R^4, far {name}: rho_A unchanged: {d == sp.zeros(4, 4)}")
say("  => over the reals every orthogonal far map, reflections included, leaves rho_A (CRY-098's content, here")
say("     with the reduced 4 x 4 matrix itself, not only expectations).")
# over C: a far conjugation is not a map of C^2 (x)_C C^2
e0 = sp.Matrix([1, 0]); e1 = sp.Matrix([0, 1])
vA = e0; vB = sp.Matrix([1, sp.I])
lhs1 = sp.kronecker_product(sp.I * vA, vB)      # (i a) x b
lhs2 = sp.kronecker_product(vA, sp.I * vB)      # a x (i b): the same vector in C^2 (x)_C C^2
say("  (i a) x b == a x (i b) in C^2 (x)_C C^2:", lhs1 == lhs2)
img1 = sp.kronecker_product(sp.I * vA, vB.conjugate())
img2 = sp.kronecker_product(vA, (sp.I * vB).conjugate())
say("  far conjugation a x b -> a x conj(b) sends them to", img1.T.tolist(), "and", img2.T.tolist(),
    "-> equal:", img1 == img2)
say("  => with the one shared i a far map must be C-linear to act on the pair at all; every C-linear far turn")
say("     leaves rho_A (section A). The one i narrows the far maps; it is not what makes them blind.")
Jstd = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])  # i on C^2 = R^4 (Re z1, Im z1, Re z2, Im z2)
Kc = sp.diag(1, -1, 1, -1)                                                        # complex conjugation of C^2, realified
say("  complex conjugation Kc = diag(1,-1,1,-1) anticommutes with i (Kc J + J Kc = 0):", Kc * Jstd + Jstd * Kc == sp.zeros(4, 4))
KO = sp.kronecker_product(sp.eye(4), Kc)
dK = (ptrace_B(KO * rho_r * KO.T, 4, 4) - ptrace_B(rho_r, 4, 4)).applyfunc(sp.expand)
say("  over the reals the far conjugation Kc is an orthogonal map and leaves rho_A:", dK == sp.zeros(4, 4))
say("  (slip fixed: a first version tested quaternion conjugation against left i; that pair does not anticommute,")
say("   conj(i q) = -conj(q) i is RIGHT multiplication; the test above is the right one.)")

# ---------------------------------------------------------------------------------------------------------------
say("")
say("== C. A far reading that IS kept and conditioned on changes rho_A (steering); QUA-089 removes it")
S = sp.Matrix([0, 1, -1, 0]) / sp.sqrt(2)
rS = S * S.H
say("  singlet rho_A =", ptrace_B(rS, 2, 2).tolist())
for lab, P in (("B reads 0", P0), ("B reads 1", P1)):
    KP = sp.kronecker_product(sp.eye(2), P)
    st = KP * rS * KP.H
    pr = st.trace()
    say(f"  {lab}: chance {pr}, conditioned rho_A =", (ptrace_B(st, 2, 2) / pr).tolist())
say("  averaged over B's outcomes: back to 1/2 * 1 (section A). Under QUA-089 the far place writes nothing,")
say("  so there is no far record to condition on: the far operation is a turn, and only section A applies.")

# ---------------------------------------------------------------------------------------------------------------
say("")
say("== D. Same rho_A <=> related by a far turn (pure states, Uhlmann / Schmidt): Z2 and 'p sees only rho_A' are one")
Psi = sp.Matrix([sp.Rational(3, 5), 0, 0, sp.Rational(4, 5)])            # 3/5|00> + 4/5|11>
b0 = sp.Matrix([sp.Rational(3, 5), 4 * sp.I / 5]); b1 = sp.Matrix([4 * sp.I / 5, sp.Rational(3, 5)])
Phi = sp.Rational(3, 5) * sp.kronecker_product(e0, b0) + sp.Rational(4, 5) * sp.kronecker_product(e1, b1)
V = b0.row_join(b1)
say("  Psi = 3/5|0,0> + 4/5|1,1>, Phi = 3/5|0,b0> + 4/5|1,b1>; rho_A equal:",
    ptrace_B(Psi * Psi.H, 2, 2) == ptrace_B(Phi * Phi.H, 2, 2), "; V = [b0 b1] unitary:",
    sp.simplify(V.H * V) == sp.eye(2), "; Phi = (1 x V) Psi:", sp.simplify(sp.kronecker_product(sp.eye(2), V) * Psi - Phi) == sp.zeros(4, 1))
say("  BY HAND: Psi = sum_k sqrt(l_k)|a_k>|b_k>, Phi = sum_k sqrt(l_k)|a_k>|b'_k> share rho_A = sum l_k|a_k><a_k|;")
say("  V|b_k> = |b'_k> extends to a unitary when dim B >= rank. So for pure states:")
say("  [p_Psi = f(rho_A(Psi)) for some f]  <=>  [p_{(1 x V)Psi} = p_Psi for every far unitary V]  (Z2).")

# ---------------------------------------------------------------------------------------------------------------
say("")
say("== E. Two chronons walking on a ring of links: the far turn, the cone, the meeting (Gaussian integers)")
NPL = 10          # places on a ring
A_PL, B_PL = 0, 4  # near place, far place; d(A, B) = 4
DIM = NPL * 2 * 2  # (place, direction R/L, spin up/down)


def idx(xp, d, s):
    return (xp * 2 + d) * 2 + s


class CM:
    """Gaussian-integer matrix: re + i im, object arrays of Python ints."""
    def __init__(self, re, im=None):
        self.re = np.array(re, dtype=object)
        self.im = np.zeros_like(self.re) if im is None else np.array(im, dtype=object)

    def __matmul__(self, o):
        return CM(self.re.dot(o.re) - self.im.dot(o.im), self.re.dot(o.im) + self.im.dot(o.re))

    def H(self):
        return CM(self.re.T.copy(), -self.im.T.copy())

    def T(self):
        return CM(self.re.T.copy(), self.im.T.copy())

    def scale(self, c):
        return CM(self.re * c, self.im * c)

    def eq(self, o):
        return bool(np.all(self.re == o.re) and np.all(self.im == o.im))

    def sub(self, rows, cols):
        return CM(self.re[np.ix_(rows, cols)], self.im[np.ix_(rows, cols)])


def zeros(n, m):
    return CM(np.zeros((n, m), dtype=object) * 0)


def from_complex_list(L):
    re = [[int(sp.re(e)) for e in row] for row in L]
    im = [[int(sp.im(e)) for e in row] for row in L]
    return CM(re, im)


# coin on (direction, spin), scaled by 25: C4 = (|R><R| x S + |L><L| x S') (C_d x 1)
Cd = sp.Matrix([[3, 4 * sp.I], [4 * sp.I, 3]])          # 5 x unitary
Sr = sp.Matrix([[3, -4], [4, 3]]); Sl = sp.Matrix([[3, 4], [-4, 3]])  # 5 x rotations
PR = sp.Matrix([[1, 0], [0, 0]]); PL = sp.Matrix([[0, 0], [0, 1]])
C4 = (sp.kronecker_product(PR, Sr) + sp.kronecker_product(PL, Sl)) * sp.kronecker_product(Cd, sp.eye(2))
say("  coin C4/25 unitary:", sp.simplify(C4.H * C4 / 625) == sp.eye(4))
Wre = np.zeros((DIM, DIM), dtype=object) * 0; Wim = np.zeros((DIM, DIM), dtype=object) * 0
for xp in range(NPL):
    for din, sin in itertools.product(range(2), range(2)):
        for dout, sout in itertools.product(range(2), range(2)):
            c = C4[dout * 2 + sout, din * 2 + sin]
            if c == 0:
                continue
            xn = (xp + 1) % NPL if dout == 0 else (xp - 1) % NPL   # R moves +1, L moves -1: one link a step
            Wre[idx(xn, dout, sout), idx(xp, din, sin)] += int(sp.re(c))
            Wim[idx(xn, dout, sout), idx(xp, din, sin)] += int(sp.im(c))
W = CM(Wre, Wim)   # 25 x the one-walker step
WHW = W.H() @ W
say("  step W/25 unitary on", DIM, "states:", WHW.eq(CM(np.eye(DIM, dtype=object) * 625)))

# the far turn: U on the spin of whatever is at place B (both directions), identity elsewhere; scaled by 5
Uspin = sp.Matrix([[1 + 2 * sp.I, 2 + 4 * sp.I], [-2 + 4 * sp.I, 1 - 2 * sp.I]])  # 5 x the unit quaternion (1,2,2,4)/5
say("  far turn U = (1 + 2i + 2j + 4k)/5:", Uspin.tolist(), "/5, unitary:", sp.simplify(Uspin.H * Uspin / 25) == sp.eye(2))
ure = np.eye(DIM, dtype=object) * 5; uim = np.zeros((DIM, DIM), dtype=object) * 0
for d in range(2):
    for s1, s2 in itertools.product(range(2), range(2)):
        ure[idx(B_PL, d, s1), idx(B_PL, d, s2)] = int(sp.re(Uspin[s1, s2]))
        uim[idx(B_PL, d, s1), idx(B_PL, d, s2)] = int(sp.im(Uspin[s1, s2]))
u = CM(ure, uim)

# initial pair: walker 1 at A, walker 2 at B, spins 3/5|up,down> - 4/5|down,up>, directions turned; scale 125
Psi0 = zeros(DIM, DIM)
dir1 = {0: (3, 0), 1: (0, 4)}   # walker 1: (3 R + 4i L)/5
dir2 = {0: (4, 0), 1: (3, 0)}   # walker 2: (4 R + 3 L)/5
spin = {(0, 1): 3, (1, 0): -4}
for (s1, s2), cs in spin.items():
    for d1, (r1, i1) in dir1.items():
        for d2, (r2, i2) in dir2.items():
            c = complex(r1, i1) * complex(r2, i2) * cs
            Psi0.re[idx(A_PL, d1, s1), idx(B_PL, d2, s2)] = int(c.real)
            Psi0.im[idx(A_PL, d1, s1), idx(B_PL, d2, s2)] = int(c.imag)
# Psi as a DIM x DIM coefficient matrix: Psi[i1, i2]; (X x Y) Psi = X Psi Y^T


def step_product(P):
    return W @ P @ W.T()


def meet(P):
    """When both walkers are at one place, swap their spins (a two-body turn at that place)."""
    Q = CM(P.re.copy(), P.im.copy())
    for xp in range(NPL):
        for d1, d2, s1, s2 in itertools.product(range(2), range(2), range(2), range(2)):
            Q.re[idx(xp, d1, s1), idx(xp, d2, s2)] = P.re[idx(xp, d1, s2), idx(xp, d2, s1)]
            Q.im[idx(xp, d1, s1), idx(xp, d2, s2)] = P.im[idx(xp, d1, s2), idx(xp, d2, s1)]
    return Q


def step_meet(P):
    return meet(step_product(P))


def rho1(P):
    return P @ P.H()       # reduced state of walker 1 (unnormalised)


def rho2(P):
    return P.T() @ P.H().T()  # = (P^T)(P^T)^+ : walker 2


def blockA(M, places):
    rows = [idx(p_, d, s) for p_ in places for d in range(2) for s in range(2)]
    return M.sub(rows, rows)


def twobody_block(P, places):
    rows = [idx(p_, d, s) for p_ in places for d in range(2) for s in range(2)]
    return P.sub(rows, rows)  # amplitudes with both walkers in the region


def scaled_eq(M1, M2, f1, f2):
    """M1 / f1 == M2 / f2 exactly (integer scale factors)."""
    return M1.scale(f2).eq(M2.scale(f1))


T = 10
for label, stepper in (("product walk W x W", step_product), ("walk with a meeting (spin swap when both at one place)", step_meet)):
    say(f"  -- {label}; A = place {A_PL}, B = place {B_PL}, d(A, B) = 4")
    P = Psi0
    Q = u @ Psi0 @ u.T()          # the far turn on whatever is at B: (u x u) Psi; walker 1 has nothing at B
    say("     turn acts on walker 2 only at t = 0 ((u x u)Psi == 5 (1 x u)Psi):",
        Q.eq((Psi0 @ u.T()).scale(5)))
    first = {}
    rows = []
    for t in range(T + 1):
        # scale: Q carries an extra 25 in amplitude -> 625 in rho
        r1P, r1Q = rho1(P), rho1(Q)
        r2P, r2Q = rho2(P), rho2(Q)
        tests = {
            "rho_1 whole": scaled_eq(r1P, r1Q, 1, 625),
            "A block of rho_1": scaled_eq(blockA(r1P, [A_PL]), blockA(r1Q, [A_PL]), 1, 625),
            "A block of rho_2": scaled_eq(blockA(r2P, [A_PL]), blockA(r2Q, [A_PL]), 1, 625),
            "both-at-A amplitudes": (lambda a, b: a.re.size == 0 or scaled_eq(a @ a.H(), b @ b.H(), 1, 625))(
                twobody_block(P, [A_PL]), twobody_block(Q, [A_PL])),
            "region {9,0,1}, rho_1": scaled_eq(blockA(r1P, [9, 0, 1]), blockA(r1Q, [9, 0, 1]), 1, 625),
            "region {9,0,1}, rho_2": scaled_eq(blockA(r2P, [9, 0, 1]), blockA(r2Q, [9, 0, 1]), 1, 625),
            "rho_2 whole": scaled_eq(r2P, r2Q, 1, 625),
        }
        for kname, ok in tests.items():
            if not ok and kname not in first:
                first[kname] = t
        rows.append((t, "".join("=" if ok else "x" for ok in tests.values())))
        P, Q = stepper(P), stepper(Q)
    say("     columns:", " | ".join(tests.keys()))
    for t, s in rows:
        say(f"     t = {t:2d}: {s}")
    say("     first tick at which each differs (none = unchanged through t = 10):",
        {kname: first.get(kname, "none") for kname in tests})

# meeting chances: does walker 1 ever share a place with walker 2 before the first change of rho_1?
P = Psi0
for t in range(6):
    co = sum(P.re[idx(xp, d1, s1), idx(xp, d2, s2)] ** 2 + P.im[idx(xp, d1, s1), idx(xp, d2, s2)] ** 2
             for xp in range(NPL) for d1, d2, s1, s2 in itertools.product(range(2), range(2), range(2), range(2)))
    say(f"     product walk, t = {t}: chance both at one place (x 25^{2*t} x 125^2 scale) nonzero: {co != 0}")
    P = step_product(P)

# ---------------------------------------------------------------------------------------------------------------
say("")
say("== F. Heisenberg form on one walker: [W^-t X_A W^t, u] = 0 for t < d, and not at t = d")
for Aname, Aplaces, dist in (("A = {0}", [0], 4), ("A = {9,0,1}", [9, 0, 1], 3)):
    for Xname in ("projector on A", "spin z at A"):
        X = zeros(DIM, DIM)
        for p_ in Aplaces:
            for d in range(2):
                for s in range(2):
                    X.re[idx(p_, d, s), idx(p_, d, s)] = 1 if Xname == "projector on A" else (1 if s == 0 else -1)
        Xt = X
        firstnz = None
        res_t = []
        for t in range(0, 7):
            # Xt = W^+t X W^t scaled by 625^t
            comm = (Xt @ u)
            comm2 = (u @ Xt)
            zero = comm.eq(comm2)
            res_t.append("0" if zero else "x")
            if not zero and firstnz is None:
                firstnz = t
            Xt = W.H() @ Xt @ W
        say(f"  {Aname} (d = {dist}), X = {Xname}: t = 0..6: {''.join(res_t)}; first nonzero at t = {firstnz}")

with open(__file__.replace("run.py", "out.txt"), "w") as fh:
    fh.write("\n".join(out) + "\n")
