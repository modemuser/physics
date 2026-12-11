"""Run 1281. What is the mirror behind a horizon on four links (and eight)?  See lab_notes.md.
A: exact algebra (sympy) on the place's rule.  B: walks, mirror against plain against plain-with-conjugation-at-the-edges.
C: identities on a small four-link net.  Run from the repo root."""
import sys, json, itertools, numpy as np, sympy as sp
sys.path.insert(0, 'sims/run1224'); from netlib import *
exec(open('sims/run1228/run.py').read().split("def tests")[0].split("from netlib import *")[1])   # crystal, grid, four, ...
out = {}

# ---------------- A. exact algebra ----------------
I = sp.I; u = sp.Rational(3, 5) + I * sp.Rational(4, 5); ub = sp.conjugate(u); c = sp.Rational(3, 5)   # e^{i theta}, generic angle
def T(q, uu): return sp.Matrix(q, q, lambda i, j: 2 * c / q - (uu if i == j else 0))
def pairP(q): return sp.Matrix(q, q, lambda i, j: 1 if j == (i ^ 1) else 0)
def sim_dim(A, B, cc):
    """(dimension of {M : M A = cc B M}, largest rank of such an M), exact over Q(i):
    vec(M A - cc B M) = (A^T kron 1 - cc 1 kron B) vec M; the largest rank is that of a combination of the
    null vectors with fixed integer weights 1, 2, 3, ... (generic enough; a lower bound that is exact when it is q)"""
    from sympy import kronecker_product as kp
    from sympy.polys.matrices import DomainMatrix
    q = A.shape[0]; K = kp(A.T, sp.eye(q)) - cc * kp(sp.eye(q), B)
    dm = DomainMatrix.from_Matrix(K).convert_to(sp.QQ_I); ns = dm.nullspace().to_Matrix()
    if ns.shape[0] == 0: return 0, 0
    v = sp.zeros(1, q * q)
    for k in range(ns.shape[0]): v += ((k + 1) ** 2 + 3 * k) * ns.row(k)
    M = sp.Matrix(q, q, list(v)).T            # vec is column-major
    return ns.shape[0], DomainMatrix.from_Matrix(M).convert_to(sp.QQ_I).rank()
def eig_closed(q, uu):
    return {sp.simplify(2 * c - uu): 1, sp.simplify(-uu): q - 1}
def eig_old(A):
    """eigenvalues with multiplicity, exact: the factors of the characteristic polynomial over Q(i)"""
    lam = sp.symbols('lam'); cp = sp.factor_list(sp.expand((A - lam * sp.eye(A.shape[0])).det(method='berkowitz')), gaussian=True)
    outd = {}
    for f, mlt in cp[1]:
        for rt in sp.roots(sp.Poly(f, lam)):
            outd[sp.simplify(rt)] = outd.get(sp.simplify(rt), 0) + mlt * sp.roots(sp.Poly(f, lam))[rt]
    return outd
A = {}
for q in (2, 3, 4, 6, 8):
    Tp, Tm = T(q, u), T(q, ub)
    row = {"link labels": {"dim M T = T(-th) M": sim_dim(Tp, Tm, 1), "dim M T = -T(-th) M": sim_dim(Tp, Tm, -1),
                           "eig T(th)": {str(k): v for k, v in eig_closed(q, u).items()}, "eig T(-th)": {str(k): v for k, v in eig_closed(q, ub).items()},
                           "trace T(th)": str(sp.simplify(Tp.trace())), "trace T(-th)": str(sp.simplify(Tm.trace()))}}
    # any phase cc: the eigenvalue sets must match after multiplying by cc; test every cc that maps one eigenvalue onto one
    ep, em = eig_closed(q, u), eig_closed(q, ub); ok = []
    assert sp.expand((Tp - (2*c-u)*sp.eye(q)) * sp.ones(q,1)) == sp.zeros(q,1) and sp.expand(Tp * sp.Matrix([1,-1]+[0]*(q-2)) + u*sp.Matrix([1,-1]+[0]*(q-2))) == sp.zeros(q,1)
    for a in ep:
        for b in em:
            cc = sp.simplify(b / a)
            if sorted([(sp.simplify(cc * k), v) for k, v in ep.items()], key=str) == sorted([(sp.simplify(k), v) for k, v in em.items()], key=str): ok.append(str(cc))
    row["link labels"]["phases cc with matching eigenvalues"] = sorted(set(ok))
    if q % 2 == 0:
        P = pairP(q); Cp, Cm = P * Tp, P * Tm
        row["travel labels"] = {"dim M PT = PT(-th) M": sim_dim(Cp, Cm, 1), "dim with minus": sim_dim(Cp, Cm, -1),
                                "eig PT(th), numeric": sorted([str(np.round(z, 9)) for z in np.linalg.eigvals(np.array(Cp, dtype=complex))]), "eig PT(-th), numeric": sorted([str(np.round(z, 9)) for z in np.linalg.eigvals(np.array(Cm, dtype=complex))]),
                                "trace of square, th": str(sp.simplify((Cp * Cp).trace())), "trace of square, -th": str(sp.simplify((Cm * Cm).trace()))}
        D = sp.diag(*[(-1) ** i for i in range(q)])
        row["travel labels"]["D=diag(1,-1,..) works"] = bool(sp.simplify(D * Cp * D - Cm) == sp.zeros(q, q))
    # named candidates in link labels
    R = sp.eye(q) - sp.Rational(2, q) * sp.ones(q, q); Sw = pairP(q) if q % 2 == 0 else None
    cand = {"1-(2/q)J": R}
    if Sw is not None: cand["swap in pairs"] = Sw
    res = {}
    for name, Ms in cand.items():
        Ms = Ms if isinstance(Ms, list) else [Ms]
        res[name] = any(sp.expand(M * Tp - s * Tm * M) == sp.zeros(q, q) for M in Ms for s in (1, -1))
    row["named candidates give T(-th) = +-M T M^-1"] = res
    A[q] = row
    print(f"q={q}: link labels dim(+)={row['link labels']['dim M T = T(-th) M']} dim(-)={row['link labels']['dim M T = -T(-th) M']}"
          f" phases={row['link labels']['phases cc with matching eigenvalues']}" + (f"; travel labels dim(+)={row['travel labels']['dim M PT = PT(-th) M']} D works={row['travel labels']['D=diag(1,-1,..) works']}" if q % 2 == 0 else "")
          + f"; named {res}")
out["A"] = A
# symbolic trace check in theta
th = sp.symbols('theta', real=True); qq = sp.symbols('q', positive=True)
trd = sp.simplify(sp.expand_complex((-qq * sp.exp(-I * th) + 2 * sp.cos(th)) - (-qq * sp.exp(I * th) + 2 * sp.cos(th))))
out["A_trace_difference T(-th)-T(th)"] = str(trd); print("trace T(-th) - trace T(th) =", trd)

# ---------------- B. walks ----------------
def ring(n):
    pos = np.zeros((n, 3)); pos[:, 0] = np.arange(n); src = np.repeat(np.arange(n), 2); dst = np.stack([(np.arange(n) + 1) % n, (np.arange(n) - 1) % n], 1).ravel()
    return pos, float(n), src, dst
def walk(name, net4, RH, R0, w, m, T, every):
    pos, L, src, dst = net4; net = Net(pos, L, src, dst, 1.0); q = net.q
    mid = np.array([L / 2, (L / 2 if np.ptp(pos[:, 1]) > 0 else 0), (L / 2 if np.ptp(pos[:, 2]) > 0 else 0)])
    h = net.nearest(mid); d = net.rel(net.pos[h]); r = np.sqrt((d ** 2).sum(1))
    uu = RH / np.maximum(r, 1.0); N = clock(uu); inS = uu > 1
    start = net.pos[h] + np.array([R0, 0, 0]); f0 = net.packet(start, w).real.astype(complex); f0 /= np.sqrt((abs(f0) ** 2).sum())
    edge = inS[net.src] != inS[net.dst]; inD = inS[net.dst]
    fM, fB, fE = f0.copy(), f0.copy(), f0.copy(); thM, thP = m * N, m * np.abs(N)
    def arr(f): return np.bincount(net.dst, weights=f.real, minlength=net.P) + 1j * np.bincount(net.dst, weights=f.imag, minlength=net.P)
    def wr(f): return (2 / q) * abs(arr(f)) ** 2 - np.bincount(net.dst, weights=abs(f) ** 2, minlength=net.P)
    # Im kind: pairs of links arriving at one place, in the order of their index
    order = np.argsort(net.dst, kind='stable'); qi = int(q[0]); grp = order.reshape(net.P, qi) if np.all(q == qi) else None
    def imk(f):
        g = f[grp]; s = np.zeros(net.P)
        for a in range(qi):
            for b in range(a + 1, qi): s += (np.conj(g[:, a]) * g[:, b]).imag
        return s
    rows = []; maxdE = maxdB = 0.0; maxwE = maxIE_out = maxIE_in = 0.0
    for t in range(T + 1):
        eM, eB, eE = abs(fM) ** 2, abs(fB) ** 2, abs(fE) ** 2; pk = eM.max()
        maxdE = max(maxdE, abs(eM - eE).max() / pk); maxdB = max(maxdB, abs(eM - eB).max() / pk)
        wM, wB, wE = wr(fM), wr(fB), wr(fE); IM, IE = imk(fM), imk(fE)
        maxwE = max(maxwE, abs(wM - wE).max() / pk)
        maxIE_out = max(maxIE_out, abs(IM - IE)[~inS].max() / pk); maxIE_in = max(maxIE_in, abs(IM + IE)[inS].max() / pk)
        if t % every == 0:
            tot = eM.sum(); dens = np.bincount(net.dst, weights=eM, minlength=net.P)
            rows.append(dict(t=t, inside=float(dens[inS].sum() / tot), w_in_mirror=float(wM[inS].sum() / tot), w_in_bare=float(wB[inS].sum() / tot),
                             w_in_edgeconj=float(wE[inS].sum() / tot), w_out_mirror=float(wM[~inS].sum() / tot), w_out_bare=float(wB[~inS].sum() / tot),
                             I_in_mirror=float(IM[inS].sum() / tot), I_in_edgeconj=float(IE[inS].sum() / tot),
                             dens_mirror_vs_bare=float(abs(eM - eB).max() / pk), squares=float(tot)))
        fM = net.step_body(fM, thM); fB = net.step_body(fB, thP); fE = net.step_body(fE, thP); fE[edge] = np.conj(fE[edge])
    res = dict(places=int(net.P), links_a_place=float(q.mean()), places_inside=int(inS.sum()), max_dens_mirror_minus_edgeconj_over_peak=maxdE,
               max_dens_mirror_minus_bare_over_peak=maxdB, max_w_mirror_minus_edgeconj_over_peak=maxwE,
               max_Im_kind_mirror_minus_edgeconj_outside=maxIE_out, max_Im_kind_mirror_plus_edgeconj_inside=maxIE_in, rows=rows)
    print(f"\n{name}: {net.P} places, {q.mean():.0f} links a place, {inS.sum()} inside")
    print(f"  density: |mirror - edge-conj| max {maxdE:.1e} of the peak; |mirror - bare plain| max {maxdB:.2e} of the peak")
    print(f"  written w: |mirror - edge-conj| max {maxwE:.1e}; Im kind: outside |mirror - edge-conj| {maxIE_out:.1e}, inside |mirror + edge-conj| {maxIE_in:.1e}")
    print("   tick  inside  w_in mirror  w_in bare  w_in edgeconj  w_out mirror  w_out bare  I_in mirror  I_in edgeconj  dens m-b  squares")
    for rr in rows:
        print(f"  {rr['t']:5d}  {rr['inside']:.3f}   {rr['w_in_mirror']:+.4f}    {rr['w_in_bare']:+.4f}     {rr['w_in_edgeconj']:+.4f}      {rr['w_out_mirror']:+.4f}     {rr['w_out_bare']:+.4f}    {rr['I_in_mirror']:+.4f}      {rr['I_in_edgeconj']:+.4f}     {rr['dens_mirror_vs_bare']:.1e}  {rr['squares']:.12f}")
    return res
out["B_line"] = walk("line", ring(1801), 300.0, 600.0, 30.0, 1.2, 1200, 100)
out["B_four"] = walk("four links (diamond)", four(48), 10.0, 18.0, 3.0, 1.0, 60, 6)
out["B_eight"] = walk("eight links", lattice(20), 10.0, 18.0, 3.0, 1.0, 60, 6)

# ---------------- C. identities on a small four-link net ----------------
from scipy.sparse import coo_matrix
pos, L, src, dst = four(16); net = Net(pos, L, src, dst, 1.0); nl = len(src); rng7 = np.random.default_rng(7); thr = rng7.uniform(-1.5, 1.5, net.P)
def Umat(th):
    rows_, cols_, vals = [], [], []
    for j in range(nl):
        x = src[j]; ins = np.where(dst == x)[0]
        for k in ins: rows_.append(j); cols_.append(k); vals.append(2 * np.cos(th[x]) / net.q[x])
        rows_.append(j); cols_.append(net.rev[j]); vals.append(-np.exp(1j * th[x]))
    return coo_matrix((vals, (rows_, cols_)), shape=(nl, nl)).toarray()
U, Um = Umat(thr), Umat(-thr); Rm = np.zeros((nl, nl)); Rm[np.arange(nl), net.rev] = 1
inv = {tuple(p.astype(int)): i for i, p in enumerate(pos)}; Pi_place = np.array([inv[tuple(((1 - p.astype(int)) % int(L)))] for p in pos])
lk = {(s, t): j for j, (s, t) in enumerate(zip(src, dst))}; Pi = np.zeros((nl, nl))
for j in range(nl): Pi[lk[(Pi_place[src[j]], Pi_place[dst[j]])], j] = 1
C = dict(conj_U_conj_minus_Umirror=float(abs(np.conj(U) - Um).max()), U_unitary=float(abs(U.conj().T @ U - np.eye(nl)).max()),
         U_adjoint_minus_R_Umirror_R=float(abs(U.conj().T - Rm @ Um @ Rm).max()),
         parity_Pi_U_Pi_minus_U_of_theta_Pi=float(abs(Pi @ U @ Pi.T - Umat(thr[Pi_place])).max()),
         parity_Pi_U_Pi_minus_Umirror=float(abs(Pi @ U @ Pi.T - Umat(-thr[Pi_place])).max()),
         spectrum_U_vs_Umirror_uniform=None)
Uu, Uum = Umat(np.full(net.P, 0.7)), Umat(np.full(net.P, -0.7)); ev1 = np.sort_complex(np.round(np.linalg.eigvals(Uu), 9)); ev2 = np.sort_complex(np.round(np.linalg.eigvals(Uum), 9))
C["spectrum_U_vs_Umirror_uniform"] = float(abs(ev1 - ev2).max())
C["spectrum_U_vs_Umirror_random_field"] = float(abs(np.sort_complex(np.round(np.linalg.eigvals(U), 9)) - np.sort_complex(np.round(np.linalg.eigvals(Um), 9))).max())
out["C"] = C; print("\nC (four links, box 16, random turn field, seed 7):", json.dumps(C, indent=1))
json.dump(out, open('sims/run1281/results.json', 'w'), indent=1, default=str)
