"""Run 2244: taking out the one i (CRY-857). What breaks, what survives.

Conventions of run 2220 (H): a chronon q = z1 + z2 j in R^4; the complex unit of one chronon is I = L_i (left
multiplication by i); the readings along a direction n are A_n = -L_i R_n (symmetric involutions, C-linear).
The one i (CRY-857) on a pair: (I x 1) Psi = (1 x I) Psi, i.e. (I x I) Psi = -Psi (the agree sector).

Parts
  A  sectors of R^4 (x)_R R^4                              exact (sympy)
  B  Bell inside one pair, per meaning                        exact (sympy)
  C  Renou's network functional per meaning                   see-saw (numpy, lower bounds); upper bound cited
  D  Born's envariance step (CRY-2062) per sector             exact (sympy)
  E  Dirac dispersion of one walker with a real K             exact (sympy)
  F  quaternionic: no chosen i at all                         exact (sympy) + by hand
"""
import sys
import numpy as np
import sympy as sp

sys.path.insert(0, "<local-path>")
import renou as R  # noqa: E402  (run 1790's functional and see-saw pieces; functional checked in CRY-866)

def hdr(t): print("\n" + "=" * 8, t, "=" * 8); sys.stdout.flush()
Q = sp.Matrix
K = lambda A, B: sp.kronecker_product(A, B)

def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return [a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2]
E4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
Lm = lambda p: Q(4, 4, lambda r, c: qmul(p, E4[c])[r])
Rm = lambda p: Q(4, 4, lambda r, c: qmul(E4[c], p)[r])
q1, qi, qj, qk = [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]
I4 = Lm(qi)
def A_n(n): return -I4 * Rm([0] + list(n))
II = K(I4, I4)
P_ag = (sp.eye(16) - II) / 2     # (I x 1) = (1 x I): the one i on the pair
P_cj = (sp.eye(16) + II) / 2     # (I x 1) = -(1 x I): the conjugate sector

# ------------------------------------------------------------------ A
hdr("A. Sectors of two chronons combined over R")
print("rank agree sector:", P_ag.rank(), " rank conjugate sector:", P_cj.rank(), " (of 16)")
print("readings A_n x A_m commute with I x I (keep each sector):",
      all((K(A_n(a), A_n(b)) * II - II * K(A_n(a), A_n(b))) == sp.zeros(16)
          for a in ([1,0,0],[0,1,0],[0,0,1]) for b in ([1,0,0],[0,1,0],[0,0,1])))

# ------------------------------------------------------------------ B
hdr("B. Bell inside one pair: P3's difference 1 (x) j - j (x) 1 by sector")
e1, ej = Q(q1), Q(qj)
Dr = K(e1, ej) - K(ej, e1)
a3 = sp.symbols("a1:4", real=True); b3 = sp.symbols("b1:4", real=True)
def Egen(D):
    num = (D.T * K(A_n(a3), A_n(b3)) * D)[0]; den = (D.T * D)[0]
    return sp.factor(sp.expand(num / den))
def corr_matrix(D):
    ax = ([1,0,0],[0,1,0],[0,0,1])
    return Q(3, 3, lambda r, c: sp.nsimplify((D.T * K(A_n(ax[r]), A_n(ax[c])) * D)[0] / (D.T * D)[0]))
def chsh_max(Tm):  # Horodecki: 2 sqrt(s1^2 + s2^2), s the two largest singular values
    s = sorted([sp.sqrt(x) for x in (Tm.T * Tm).eigenvals(multiple=True)], reverse=True)
    return sp.nsimplify(2 * sp.sqrt(s[0]**2 + s[1]**2))
for name, D in (("(a0) one i per pair (agree sector)", P_ag * Dr),
                ("conjugate sector", P_cj * Dr),
                ("(a1) no identification (P3's real difference, both sectors)", Dr)):
    Tm = corr_matrix(D)
    print(f"{name}: E(a,b) = {Egen(D)};  T = {list(Tm)};  CHSH max = {chsh_max(Tm)}")
print("weights of P3's real difference in the two sectors:", (Dr.T*P_ag*Dr)[0], (Dr.T*P_cj*Dr)[0])

# ------------------------------------------------------------------ C
hdr("C. Renou's network functional T (see-saw lower bounds; Renou et al. Thm 3: real QM <= 7.6605)")
rng = np.random.default_rng(2244)
Inp = np.array(I4.tolist(), dtype=float)
PAG = np.array(P_ag.tolist(), dtype=float)

def proj_comm(M, J):  # projection onto the commutant of a complex structure J (J^2 = -1, J^T = -J)
    return (M - J @ M @ J) / 2

def csign(M):
    """sign of an I-commuting symmetric 4x4, computed on C^2 so the result is exactly C-linear."""
    M = proj_comm(R.sym(M), Inp)
    Mc = np.array([[M[2*r, 2*c] + 1j * M[2*r+1, 2*c] for c in range(2)] for r in range(2)])
    Mc = (Mc + Mc.conj().T) / 2
    S = R.sign_obs(Mc)
    out = np.zeros((4, 4))
    for r in range(2):
        for c in range(2):
            out[2*r:2*r+2, 2*c:2*c+2] = [[S[r, c].real, -S[r, c].imag], [S[r, c].imag, S[r, c].real]]
    return out

def top_in(H, P):
    w, V = np.linalg.eigh(P @ H @ P - 50.0 * (np.eye(len(P)) - P))
    return V[:, -1]

def seesaw_model(model, rounds=300, tol=1e-11):
    """model: 'complex' (one i, C^2 each), 'real2' (Regina's rebits), 'a0' (R^4 each with own I, each source in
    its agree sector, Alice/Charlie C-linear for their own I, Bob any real projective 4-outcome measurement),
    'a1' (as a0 but sources anywhere in R^16)."""
    if model == 'complex':
        return R.seesaw((2, 2, 2, 2), rng, cplx=True, rounds=rounds)[0]
    if model == 'real2':
        return R.seesaw((2, 2, 2, 2), rng, cplx=False, rounds=rounds)[0]
    d = 4
    def rnd_cobs():
        M = rng.normal(size=(d, d)); M = M + M.T
        return csign(M)
    A = [rnd_cobs() for _ in range(3)]; C = [rnd_cobs() for _ in range(6)]
    O = R.random_orth(16, rng, False); ranks = [4] * 4
    idx = np.cumsum([0] + ranks)
    Pi = [O[:, idx[k]:idx[k+1]] @ O[:, idx[k]:idx[k+1]].T for k in range(4)]
    P = PAG if model == 'a0' else np.eye(16)
    phi1 = top_in(rng.normal(size=(16, 16)) + rng.normal(size=(16, 16)).T, P).reshape(d, d)
    phi2 = top_in(rng.normal(size=(16, 16)) + rng.normal(size=(16, 16)).T, P).reshape(d, d)
    last = -1e9
    for _ in range(rounds):
        Phi = np.einsum('ab,cd->abcd', phi1, phi2)
        A = [csign(m) for m in R.env_A(Phi, C, Pi, d, d)]
        C = [csign(m) for m in R.env_C(Phi, A, Pi, d, d)]
        Gs = R.env_B(Phi, A, C, d, d)
        O, _ = R.bob_step(O, ranks, Gs, iters=30)
        Pi = [O[:, idx[k]:idx[k+1]] @ O[:, idx[k]:idx[k+1]].T for k in range(4)]
        phi1 = top_in(R.env_phi1(phi2, A, C, Pi, d, d), P).reshape(d, d)
        phi2 = top_in(R.env_phi2(phi1, A, C, Pi, d, d), P).reshape(d, d)
        v = R.Tval(phi1, phi2, A, C, Pi)
        if abs(v - last) < tol: break
        last = v
    # checks: observables C-linear, states in sector
    assert all(np.allclose(X @ Inp, Inp @ X) for X in A + C)
    assert np.allclose(P @ phi1.reshape(-1), phi1.reshape(-1)) and np.allclose(P @ phi2.reshape(-1), phi2.reshape(-1))
    return v

results = {}
for model, starts in (("complex", 6), ("real2", 20), ("a0", 30), ("a1", 30)):
    vals = [seesaw_model(model) for _ in range(starts)]
    results[model] = max(vals)
    print(f"{model:8s} best of {starts}: {max(vals):.6f}   (spread {min(vals):.4f} .. {max(vals):.4f})")
print("6 sqrt2 =", float(6*sp.sqrt(2)), " 4 sqrt3 =", float(4*sp.sqrt(3)), " 4 + 2 sqrt2 =", float(4+2*sp.sqrt(2)),
      " real bound (Renou Thm 3) 7.6605;  Chen et al. 2022: 8.09(1)")

# ------------------------------------------------------------------ D
hdr("D. Born's envariance step (CRY-2062) without the one i")
# complex basis of one chronon: |0> = 1, |1> = j; i acts as I = L_i
basis = [Q(q1), Q(qj)]
def emb(cmat, P):
    """realify sum c_kl |k>|l> into the sector P: c acts on the first factor by Re c + Im c I."""
    v = sp.zeros(16, 1)
    for k in range(2):
        for l in range(2):
            c = sp.nsimplify(cmat[k][l])
            v += K((sp.re(c) * sp.eye(4) + sp.im(c) * I4) * basis[k], basis[l])
    return sp.simplify(P * v)
z = 1 + sp.I * sp.sqrt(2); u = sp.simplify(z / sp.conjugate(z))
print("u = z / conj z =", sp.simplify(sp.expand_complex(u)), " |u| =", sp.simplify(sp.Abs(u)))
def phase_on(uu):  # diag(u, 1) on one chronon, real 4x4: rotation in span{1, i}, identity on {j, k}
    return sp.simplify(sp.re(uu) * sp.diag(1, 1, 0, 0) + sp.im(uu) * I4 * sp.diag(1, 1, 0, 0) + sp.diag(0, 0, 1, 1))
DA, DAc = phase_on(u), phase_on(sp.conjugate(u))
psi = [[(1 - sp.I*sp.sqrt(2))/2, 0], [0, sp.Rational(1, 2)]]    # CRY-2034's pair
sing = [[0, 1], [-1, 0]]
def rhoA(v):
    M = v.reshape(4, 4)  # v[a*4+b]
    return sp.simplify(M * M.T)
def far_undo(v, D):
    """Is there a real 4x4 X on B with (D x 1) v = (1 x X) v ?  solve linearly; return residual and X."""
    xs = sp.symbols("x0:16", real=True); X = Q(4, 4, xs)
    eqs = list(sp.simplify(K(D, sp.eye(4)) * v - K(sp.eye(4), X) * v))
    sol = sp.solve(eqs, xs, dict=True)
    return (len(sol) > 0), (X.subs(sol[0]) if sol else None)
for sname, cm in (("CRY-2034's pair", psi), ("singlet", sing)):
    Va, Vc = emb(cm, P_ag), emb(cm, P_cj)
    for lab, v in (("agree sector (one i in the pair)", Va), ("conjugate sector", Vc),
                   ("superposition of both sectors", Va + Vc)):
        okA = sp.simplify(DA * rhoA(v) * DA.T - rhoA(v)) == sp.zeros(4)
        found, X = far_undo(v, DA)
        extra = ""
        if found:
            is_u = sp.simplify(X - phase_on(u)) == sp.zeros(4)
            is_uc = sp.simplify(X - phase_on(sp.conjugate(u))) == sp.zeros(4)
            extra = f"; far undo = diag({'u' if is_u else ('conj u' if is_uc else '?')}, 1) on B"
        print(f"{sname}, {lab}: rho_A blind to diag(u,1): {okA}; undone by a far real map: {found}{extra}")
print("P3's real difference (CRY-2037 H) = emb(singlet) in both sectors:",
      sp.simplify(Dr - (emb(sing, P_ag) + emb(sing, P_cj))) == sp.zeros(16, 1) or
      sp.simplify(Dr + (emb(sing, P_ag) + emb(sing, P_cj))) == sp.zeros(16, 1))
# a reading that sees the phase on the cross-sector state: C-linear reading on A along x (A_n(1,0,0))
v = emb(psi, P_ag) + emb(psi, P_cj)
for n in ([1, 0, 0], [0, 1, 0]):
    before = sp.nsimplify(sp.simplify((v.T * K(A_n(n), sp.eye(4)) * v)[0] / (v.T * v)[0]))
    w = K(DA, sp.eye(4)) * v
    after = sp.nsimplify(sp.simplify((w.T * K(A_n(n), sp.eye(4)) * w)[0] / (w.T * w)[0]))
    print(f"cross-sector state, A's reading along {n}: before {before}, after the phase {after}")

# ------------------------------------------------------------------ E
hdr("E. Dirac dispersion of one walker, real form (CRY-724), no shared i")
k, m, lam = sp.symbols("k m lambda", real=True)
Rot = lambda t: Q([[sp.cos(t), -sp.sin(t)], [sp.sin(t), sp.cos(t)]])
U = sp.diag(Rot(k), Rot(-k))                     # two hands realified, each with its own plane
Kr = K(Q([[0, -1], [1, 0]]), sp.eye(2))          # swap of hands times the hand's sign; real, K^2 = -1
print("K^2 = -1:", sp.simplify(Kr*Kr + sp.eye(4)) == sp.zeros(4), "; K U K^-1 = U^-1:",
      sp.simplify(Kr*U*Kr.inv() - U.inv()) == sp.zeros(4))
W = (sp.cos(m) * sp.eye(4) - sp.sin(m) * Kr) * U
print("W orthogonal:", sp.simplify(W.T*W - sp.eye(4)) == sp.zeros(4),
      "; W + W^-1 = 2 cos m cos k:", sp.simplify(W + W.T - 2*sp.cos(m)*sp.cos(k)*sp.eye(4)) == sp.zeros(4))
print("char poly of W:", sp.factor(sp.simplify((W - lam*sp.eye(4)).det())))

# ------------------------------------------------------------------ F
hdr("F. No chosen i at all: quaternionic chronons (all of L_i, L_j, L_k are scalars)")
Ls = [Lm(qi), Lm(qj), Lm(qk)]; Rs = [Rm(qi), Rm(qj), Rm(qk)]
xs = sp.symbols("y0:16", real=True); X = Q(4, 4, xs)
eqs = list(X - X.T) + [e for L in Ls for e in (X*L - L*X)]
sol = sp.solve(eqs, xs, dict=True)[0]
print("one chronon: symmetric readings commuting with H:", sp.simplify(X.subs(sol)), "(real multiples of 1 only)")
# the pair: algebra generated by R_a x R_b, a, b in {1, i, j, k}
gens = [K(Rm(p), Rm(q)) for p in (q1, qi, qj, qk) for q in (q1, qi, qj, qk)]
Mgen = Q([list(g) for g in gens])
print("dim of the pair's algebra span{R_p x R_q}:", Mgen.rank(), "(16)")
Pr = (sp.eye(16) + K(Rs[0], Rs[0])) * (sp.eye(16) + K(Rs[1], Rs[1])) / 4
print("(1 + R_i x R_i)(1 + R_j x R_j)/4 is a projection of rank", Pr.rank(), "; idempotent:",
      sp.simplify(Pr*Pr - Pr) == sp.zeros(16), "; symmetric:", Pr == Pr.T,
      " -> a rank-4 idempotent in a 16-dim simple algebra with centre R: M_4(R), not M_2(H) (minimal rank 8)")
syms = [g for g in gens if g == g.T]
print("symmetric generators R_p x R_q:", len(syms), "(= 10 = dim of symmetric 4x4 real matrices)")
print("the pair's readings are a real 4-level system: H (x)_R H = M_4(R)")
