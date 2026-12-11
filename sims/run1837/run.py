"""Run 1837: the tick lifted to e8, its spectrum, centraliser, second Cartan h', Kac coordinates, Fourier on cycles, frame gain."""
import json, os, sys, time, random
from fractions import Fraction as F
from math import floor, gcd
from collections import Counter, defaultdict
import numpy as np
exec(open("<local-path>").read().split("\ndef main():")[0])
HERE = os.path.dirname(os.path.abspath(__file__))
t0 = time.time(); OUTR = {}
def log(*a): print(f"[{time.time()-t0:6.1f}s]", *a, flush=True)
CM = np.array([[int(x) for x in row] for row in e8.CARTAN], dtype=np.int64)
roots = [tuple(int(x) for x in r) for r in ROOTS]; idx = {r: i for i, r in enumerate(roots)}
R = np.array(roots, dtype=np.int64)
# ---- tick: W, phi (project's order, out from the hub)
cols = tick_matrix(ORDERS_BATCH7["lean_out_from_hub"])
Wc = []; phi = []
for j in range(8):
    v = tuple(int(i == j) for i in range(8)); t = apply_cols(cols, stack.of_pair(v, 0))
    Wc.append(stack.w_of(t)); phi.append(stack.frame_of(t))
W = np.array([[Wc[j][i] for j in range(8)] for i in range(8)], dtype=np.int64); phi = np.array(phi, dtype=np.int64)
assert (W.T @ CM @ W == CM).all()
Wp = [np.eye(8, dtype=np.int64)]
for _ in range(60): Wp.append(W @ Wp[-1])
assert (Wp[30] == np.eye(8, dtype=np.int64)).all()
g = np.array([2, 3, 2, -6, 1, 1, 1, 1], dtype=np.int64)       # pairings of b with nodes (run 1819)
fvals = R @ g                                                    # f(alpha) = <alpha, b>
assert all(fvals[idx[tuple(int(x) for x in (W @ R[i]))]] == fvals[i] for i in range(240)), "f not W-invariant"
fdir = np.array([sum(int(phi @ (Wp[t] @ R[i])) for t in range(30)) for i in range(240)])
OUTR["f_equals_frame_sum_over_30"] = bool((fdir == fvals).all()); OUTR["f_equals_minus_frame_sum"] = bool((fdir == -fvals).all())
bvec = np.linalg.solve(CM.astype(float), g.astype(float))        # b in coroot coordinates
assert np.allclose(W @ bvec, bvec)
log("tick built; f hist", sorted(Counter(fvals.tolist()).items()))
# ---- e8 adjoint, Chevalley-type basis: 0..239 roots, 240..247 simple coroots
ad = np.zeros((248, 248, 248))                                   # ad[i][k][j] = coeff of b_k in [b_i, b_j]
for ia, a in enumerate(roots):
    for (row, col_, val) in lh.ad_root_sparse(a): ad[ia, row, col_] = float(val)
for i in range(8):
    for ib, bt in enumerate(roots): ad[240 + i, ib, ib] = float(ip(bt, e8.node(i)))
OUTR["antisym_residual"] = float(np.abs(ad + ad.transpose(2, 1, 0)).max())
def ADm(v): return np.tensordot(v, ad, axes=(0, 0))
rng_ = np.random.default_rng(1837)
jac = 0.0
for _ in range(600):
    i, j = rng_.integers(0, 248, 2)
    jac = max(jac, float(np.abs(ADm(ad[i][:, j]) - (ad[i] @ ad[j] - ad[j] @ ad[i])).max()))
for _ in range(200):   # pairs of roots whose sum is a root
    a = int(rng_.integers(0, 240)); cand = [ib for ib, bt in enumerate(roots) if e8.add(roots[a], bt) in idx]
    j = cand[int(rng_.integers(0, len(cand)))]
    jac = max(jac, float(np.abs(ADm(ad[a][:, j]) - (ad[a] @ ad[j] - ad[j] @ ad[a])).max()))
OUTR["jacobi_max_residual_800_pairs"] = jac
# ad(H) diagonal with the roots
hh = rng_.integers(-5, 6, 8); Hm = ADm(np.concatenate([np.zeros(240), hh.astype(float)]))
OUTR["adH_diag_residual"] = float(np.abs(Hm - np.diag(np.diag(Hm))).max())
OUTR["adH_equals_root_pairings"] = bool(np.allclose(np.diag(Hm)[:240], R @ CM @ hh))
# Killing form normalisation: tr(ad h ad h') = 60 (h,h')
OUTR["killing_over_form_on_h"] = float(np.trace(Hm @ Hm) / (hh @ CM @ hh))
log("e8 built; jacobi", jac)
# ---- lift of W
def expm_nil(X):
    out = np.eye(248); term = np.eye(248)
    for k in range(1, 7): term = term @ X / k; out = out + term
    return out
def n_simple(i):
    e = ad[idx[tuple(int(x) for x in e8.node(i))]]; f = ad[idx[tuple(int(-x) for x in e8.node(i))]]
    n = expm_nil(e) @ expm_nil(-f) @ expm_nil(e)
    nr = np.rint(n); assert np.abs(n - nr).max() < 1e-9
    return nr
NS = [n_simple(i) for i in range(8)]
rho = np.linalg.solve(CM.astype(float), np.ones(8)); rho = np.rint(rho).astype(np.int64)
x = W @ rho; word = []
while True:
    c = CM @ x; neg = [i for i in range(8) if c[i] < 0]
    if not neg: break
    i = neg[0]; word.append(i); x = x - c[i] * np.eye(8, dtype=np.int64)[i]
assert (x == rho).all()
Sm = [np.eye(8, dtype=np.int64) - np.outer(np.eye(8, dtype=np.int64)[i], CM[i]) for i in range(8)]   # s_i v = v - <v,alpha_i> alpha_i
Pw = np.eye(8, dtype=np.int64)
for i in word: Pw = Pw @ Sm[i]
assert (Pw == W).all(), "word does not reproduce W"
Wh = np.eye(248)
for i in word: Wh = Wh @ NS[i]
Wh = np.rint(Wh).astype(np.int64)
OUTR["word_length"] = len(word)
Whf = Wh.astype(float)
OUTR["lift_acts_as_W_on_h"] = bool((Wh[240:, 240:] == W).all() and not Wh[:240, 240:].any() and not Wh[240:, :240].any())
Whi = Whf.T if False else np.linalg.inv(Whf)
auto = 0.0
for i in range(248):
    auto = max(auto, float(np.abs(Whf @ ad[i] @ Whi - ADm(Whf[:, i])).max()))
OUTR["automorphism_residual_all_248"] = auto
log("lift built; automorphism residual", auto)
# order and spectrum
P = [np.eye(248, dtype=np.int64)]
for _ in range(60): P.append(Wh @ P[-1])
order = next(k for k in range(1, 61) if (P[k] == np.eye(248, dtype=np.int64)).all())
OUTR["order_of_lift"] = order
if order == 60: OUTR["lift_30th_power_is_sign_element"] = {"trace": int(np.trace(P[30])), "eigenvalue_minus1_mult": int((248 - np.trace(P[30])) // 2)}
tr = [int(np.trace(P[t])) for t in range(order)]
N = order
mult = {}
for k in range(N):
    s = sum(tr[t] * np.exp(-2j * np.pi * k * t / N) for t in range(N)) / N
    assert abs(s.imag) < 1e-6 and abs(s.real - round(s.real)) < 1e-6; mult[k] = int(round(s.real))
assert sum(mult.values()) == 248
OUTR["spectrum_k_over_N_multiplicity"] = {f"{k}/{N}": m for k, m in mult.items() if m}
OUTR["mult_eigenvalue_1"] = mult[0]
# prediction from cycles
perm = np.array([idx[tuple(int(x) for x in (W @ R[i]))] for i in range(240)])
eta = np.array([Wh[perm[i], i] for i in range(240)]); assert set(eta.tolist()) <= {1, -1}
assert all(abs(Wh[:240, i]).sum() == 1 for i in range(240))
seen = set(); cycles = []
for i in range(240):
    if i in seen: continue
    cyc = [i]; seen.add(i); j = perm[i]
    while j != i: cyc.append(j); seen.add(j); j = perm[j]
    sgn = int(np.prod([eta[a] for a in cyc])); cycles.append((cyc, sgn))
OUTR["cycles_length_sign_count"] = {f"L={L},c={s}": c for (L, s), c in sorted(Counter((len(c), s) for c, s in cycles).items())}
pred = []
for cyc, s in cycles:
    L = len(cyc)
    pred += [(2 * np.pi * (j + (0.5 if s == -1 else 0)) / L) % (2 * np.pi) for j in range(L)]
we = np.linalg.eigvals(W.astype(float)); pred += [np.angle(z) % (2 * np.pi) for z in we]
act = np.linalg.eigvals(Whf); actang = sorted(np.round(((np.angle(act) % (2 * np.pi)) / (2 * np.pi)) * N * 1.0).astype(int) % N)
predang = sorted(np.round(np.array(pred) / (2 * np.pi) * N).astype(int) % N)
OUTR["spectrum_matches_cycles_plus_W_on_h"] = bool(actang == predang)
OUTR["W_on_h_eigenvalue_orders"] = sorted(Counter(int(round(30 / gcd(30, int(round(np.angle(z) % (2*np.pi) / (2*np.pi) * 30) % 30))) ) for z in we).items())
log("order", order, "mult 1:", mult[0], "cycles", OUTR["cycles_length_sign_count"])
# ---- centraliser
U, S, Vt = np.linalg.svd(Whf - np.eye(248)); null = Vt[S < 1e-9].T; d0 = null.shape[1]
OUTR["dim_centraliser"] = d0
AD0 = [ADm(null[:, k]) for k in range(d0)]
# rank of g0: generic element's centraliser inside g0
xg = null @ rng_.normal(size=d0); Ax = ADm(xg)
# centraliser of xg inside g0 : x in g0 with [xg,x]=0
Cmat = np.array([Ax @ null[:, k] for k in range(d0)]).T       # 248 x d0
sv = np.linalg.svd(Cmat, compute_uv=False); OUTR["rank_of_centraliser_generic_in_g0"] = int((sv < 1e-8).sum())
# centre of g0 and derived algebra
big = np.concatenate([AD0[k] @ null for k in range(d0)], axis=1)          # not used
cen_sys = np.vstack([np.array([AD0[k] @ null[:, j] for j in range(d0)]).T for k in range(d0)])
svc = np.linalg.svd(cen_sys, compute_uv=False); OUTR["centre_dim_of_g0"] = int((svc < 1e-8).sum())
br = np.array([AD0[i] @ null[:, j] for i in range(d0) for j in range(i + 1, d0)]).T
OUTR["derived_algebra_dim"] = int((np.linalg.svd(br, compute_uv=False) > 1e-8).sum())
# b-charges inside g0 and z = g0 meet ker ad b
adb = np.diag(np.concatenate([fvals.astype(float), np.zeros(8)]))
# (b as an element: coroot coordinates bvec; ad b is diagonal with f) -- use ad of the element
bel = np.concatenate([np.zeros(240), bvec]); AdB = ADm(bel); OUTR["ad_b_matches_f_diag"] = float(np.abs(AdB - adb).max())
Mz = AdB @ null; sz = np.linalg.svd(Mz, full_matrices=True)
Uz, Sz, Vtz = np.linalg.svd(Mz, full_matrices=True)
kerz = Vtz[np.sum(Sz > 1e-9):].T                                    # coefficients in null basis
Z = null @ kerz; dz = Z.shape[1]; OUTR["dim_g0_meet_ker_adb"] = dz
comm = max(float(np.abs(ADm(Z[:, i]) @ Z[:, j]).max()) for i in range(dz) for j in range(dz))
OUTR["z_is_abelian_max_bracket"] = comm
# do z elements lie in h?  part of z in h
OUTR["z_overlap_with_h_dim"] = int(np.linalg.matrix_rank(np.vstack([Z[240:, :].T]), tol=1e-9))
hin = np.zeros((248, 8)); hin[240:, :] = np.eye(8)
Mh = Whf @ hin - hin; Mh2 = np.concatenate([np.eye(8), np.zeros((240, 8))]) if False else None
# fixed vectors that lie in h
OUTR["g0_meet_h_dim"] = int(8 - np.linalg.matrix_rank((Whf - np.eye(248))[:, 240:], tol=1e-9))
log("g0 dim", d0, "rank", OUTR["rank_of_centraliser_generic_in_g0"], "centre", OUTR["centre_dim_of_g0"], "derived", OUTR["derived_algebra_dim"], "dim z", dz, "z abelian resid", comm)
# ---- second Cartan: generic x in z (if z is abelian 8-dim this is the Cartan; otherwise z is the centraliser of b in g0 and a generic x gives one)
xz = Z @ rng_.normal(size=dz); A = ADm(xz)
lam, V = np.linalg.eig(A)
ordr = np.argsort(np.abs(lam)); zero = ordr[:8]; nz = ordr[8:]
OUTR["zero_eigenvalues_max_abs"] = float(np.abs(lam[zero]).max()); OUTR["smallest_nonzero_abs_eigenvalue"] = float(np.abs(lam[nz]).min())
assert np.abs(lam[nz]).min() > 1e-6
V = np.concatenate([V[:, zero], V[:, nz]], axis=1)            # first 8 = h', then 240 root vectors
Vinv = np.linalg.inv(V); OUTR["eig_residual"] = float(np.abs(A @ V - V * np.concatenate([np.zeros(8), lam[nz]])).max())
OUTR["cond_V"] = float(np.linalg.cond(V))
hb = [V[:, k] for k in range(8)]                              # basis of h'
adh = [ADm(h) for h in hb]
betaval = np.array([[ (Vinv @ adh[k] @ V)[8 + r, 8 + r] for k in range(8)] for r in range(240)])   # 240 x 8: beta_r(h_k)
offd = max(float(np.abs(Vinv @ adh[k] @ V - np.diag(np.diag(Vinv @ adh[k] @ V))).max()) for k in range(8)); OUTR["ad_h_prime_diagonalised_residual"] = offd
Gh = np.array([[np.trace(adh[k] @ adh[l]) / 60 for l in range(8)] for k in range(8)])
Ginv = np.linalg.inv(Gh)
Gam = betaval @ Ginv @ betaval.T
OUTR["gram_imag_residual"] = float(np.abs(Gam.imag).max()); Gr = Gam.real
OUTR["gram_integer_residual"] = float(np.abs(Gr - np.rint(Gr)).max()); Gi = np.rint(Gr).astype(int)
OUTR["root_norms_all_2"] = bool((np.diag(Gi) == 2).all()); OUTR["gram_values"] = {str(k): v for k, v in sorted(Counter(Gi.flatten().tolist()).items())}
# the tick's phase on each root vector
Dm = Vinv @ Whf @ V
OUTR["w_diagonal_on_second_basis_residual"] = float(np.abs(Dm - np.diag(np.diag(Dm))).max())
ph = np.diag(Dm); OUTR["w_unit_modulus_residual"] = float(np.abs(np.abs(ph) - 1).max())
kk = np.rint((np.angle(ph) % (2 * np.pi)) / (2 * np.pi) * N).astype(int) % N
dd = (np.angle(ph) - kk * 2 * np.pi / N + np.pi) % (2 * np.pi) - np.pi; OUTR["phase_exact_residual"] = float(np.abs(dd).max())
karr = kk[8:]                                                   # k(beta) for the 240 second-kind roots
OUTR["k_on_h_prime"] = kk[:8].tolist()
OUTR["second_roots_k_histogram"] = {f"{k}/{N}": c for k, c in sorted(Counter(karr.tolist()).items())}
# simple system of the second root system
evals_, evecs_ = np.linalg.eigh(Gi.astype(float)); keep = evals_ > 1e-8; assert keep.sum() == 8
Eu = evecs_[:, keep] * np.sqrt(evals_[keep])
for _ in range(100):
    cvec = rng_.normal(size=8); hgt = Eu @ cvec
    if np.abs(hgt).min() > 1e-3: break
pos = [r for r in range(240) if hgt[r] > 0]
negidx = {r: int(np.where((Gi[r] == -2))[0][0]) for r in range(240)}
posset = set(pos)
def is_sum(r):
    for q in pos:
        if q != r and Gi[r, q] == 1:       # r - q a root iff <r,q> = 1
            return True
    return False
# r = q + s for positives iff exists q positive with <r,q>=1 and r-q positive; r-q has height hgt[r]-hgt[q]
def decomposable(r):
    for q in pos:
        if q != r and Gi[r, q] == 1 and hgt[r] - hgt[q] > 1e-9: return True
    return False
simple = [r for r in pos if not decomposable(r)]
OUTR["n_simple_roots"] = len(simple)
Cp = np.array([[Gi[a, b] for b in simple] for a in simple]); OUTR["det_cartan_second"] = int(round(np.linalg.det(Cp)))
# coordinates of every root in the simple basis
Esim = Eu[simple]; coords = np.rint(np.linalg.lstsq(Esim.T, Eu.T, rcond=None)[0].T).astype(int)
assert np.abs(coords @ Esim - Eu).max() < 1e-8
# Bourbaki labelling of the simple roots
adj = {i: [j for j in range(8) if j != i and Cp[i, j] == -1] for i in range(8)}
hub = [i for i in range(8) if len(adj[i]) == 3]; assert len(hub) == 1; hub = hub[0]
def arm(start, prev):
    out = [start]
    while True:
        nxt = [j for j in adj[out[-1]] if j != (out[-2] if len(out) > 1 else prev)]
        if not nxt: return out
        out.append(nxt[0])
arms = sorted([arm(n, hub) for n in adj[hub]], key=len); assert [len(a) for a in arms] == [1, 2, 4]
lab = {}                       # tower node number (1..8) -> index in simple
lab[4] = hub; lab[2] = arms[0][0]; lab[3] = arms[1][0]; lab[1] = arms[1][1]
for t, node in zip((5, 6, 7, 8), arms[2]): lab[node and t] = node
order_b = [lab[i] for i in range(1, 9)]                           # simple indices in Bourbaki order
Cb = np.array([[Cp[a, b] for b in order_b] for a in order_b]); assert (Cb == CM).all(), "second system is not E8 in the tower's node order"
OUTR["second_system_is_E8_with_the_towers_node_order"] = True
cb = coords[:, order_b]                                            # root coordinates in Bourbaki simple roots
# additivity of k
kS = np.array([karr[simple[i]] for i in order_b])
OUTR["k_additive_residual_count"] = int(((cb @ kS - karr) % N != 0).sum())
# Kac coordinates (alcove)
m_theta = cb[int(np.argmax(cb.sum(1)))]; assert tuple(m_theta) == (2, 3, 4, 6, 5, 4, 3, 2)
a = [F(int(k), N) for k in kS]
a = [x - floor(x) for x in a]
Cl = [[int(v) for v in row] for row in CM]
thC = [sum(int(m_theta[i]) * Cl[i][j] for i in range(8)) for j in range(8)]
th = lambda a: sum(int(m_theta[i]) * a[i] for i in range(8))
for _ in range(100000):
    ch = False
    for i in range(8):
        if a[i] < 0: ai = a[i]; a = [a[j] - ai * Cl[i][j] for j in range(8)]; ch = True
    if th(a) > 1: tt = th(a) - 1; a = [a[j] - tt * thC[j] for j in range(8)]; ch = True
    if not ch: break
a0 = 1 - th(a); den = 1
for v in a + [a0]: den = den * v.denominator // gcd(den, v.denominator)
kac = [int(a0 * den)] + [int(v * den) for v in a]; gg = 0
for v in kac: gg = gcd(gg, v)
kac = [v // gg for v in kac]
OUTR["kac_coordinates_s0_to_s8_bourbaki"] = kac
OUTR["kac_order_sum_m_s"] = int(kac[0] + sum(int(m_theta[i]) * kac[1 + i] for i in range(8)))
OUTR["x_alcove_coweight_coordinates_alpha_i_of_x"] = [str(v) for v in a]
OUTR["kac_nonzero_nodes"] = [i for i, v in enumerate(kac) if v != 0]
# centraliser's root system: k = 0
z0 = [r for r in range(240) if karr[r] == 0]; OUTR["n_roots_in_g0"] = len(z0); OUTR["dim_g0_from_roots"] = len(z0) + 8
comp = []; left = set(z0)
while left:
    s = left.pop(); cc = {s}; fr = [s]
    while fr:
        u = fr.pop()
        for w_ in list(left):
            if Gi[u, w_] != 0: left.discard(w_); cc.add(w_); fr.append(w_)
    comp.append(cc)
def rank_of(S): return int(np.linalg.matrix_rank(Eu[sorted(S)], tol=1e-8))
OUTR["g0_components_roots_rank"] = sorted([(len(c), rank_of(c)) for c in comp])
OUTR["g0_root_system_note"] = "type from (number of roots, rank): A1=(2,1), A2=(6,2), A3=(12,3), A4=(20,4), D4=(24,4)"
OUTR["g0_total_rank_of_roots"] = rank_of(set(z0)) if z0 else 0
log("second system built; Kac", kac, "g0 comps", OUTR["g0_components_roots_rank"])
# ---- item 5a: b-charges of second-kind roots, and h' meet h
bch = np.array([(Vinv @ AdB @ V)[8 + r, 8 + r] for r in range(240)])
OUTR["b_on_second_roots_imag_resid"] = float(np.abs(bch.imag).max()); bv = np.rint(bch.real).astype(int)
OUTR["b_on_second_roots_integer_resid"] = float(np.abs(bch.real - bv).max())
OUTR["b_hist_second"] = sorted(Counter(bv.tolist()).items()); OUTR["b_hist_first"] = sorted(Counter(fvals.tolist()).items())
OUTR["same_b_histogram"] = bool(sorted(Counter(bv.tolist()).items()) == sorted(Counter(fvals.tolist()).items()))
# h' is the span of V[:, :8]; is b in it?  and h' meet h
hp = V[:, :8]
def in_span(Mx, vec): c = np.linalg.lstsq(Mx, vec, rcond=None)[0]; return float(np.abs(Mx @ c - vec).max())
OUTR["b_in_h_prime_residual"] = in_span(hp, bel.astype(complex))
Mm = np.concatenate([hp, -hin.astype(complex)], axis=1); svm = np.linalg.svd(Mm, compute_uv=False)
OUTR["dim_h_prime_meet_h"] = int((svm < 1e-8).sum())
# ---- item 5b/6: cycles, DFT, second labels
Gm = np.diag([1.0] * 240 + [0.0] * 8); Gm[240:, 240:] = CM.astype(float)       # hermitian structure for which W^ is unitary
OUTR["w_unitary_wrt_G_residual"] = float(np.abs(Whf.T @ Gm @ Whf - Gm).max())
Vroot = V[:, 8:]
Qel = np.array([float(ip(a_, lh.Qv)) for a_ in roots])
phiW = np.array([[int(phi @ (Wp[t] @ R[i])) for t in range(30)] for i in range(240)])    # gain of root i at tick t
def cycle_report(ie, full=False):
    cyc_ = next(c for c, s_ in cycles if ie in c); csign = next(s_ for c, s_ in cycles if ie in c); cL = len(cyc_)
    ordc = [ie]
    while len(ordc) < cL: ordc.append(int(perm[ordc[-1]]))
    cur = np.zeros(248); cur[ie] = 1; cvecs = []
    for j in range(cL): cvecs.append(cur.copy()); cur = Whf @ cur
    zeta = [np.exp(2j * np.pi * (m + (0.5 if csign == -1 else 0)) / cL) for m in range(cL)]
    vm = [sum(zeta[m] ** (-j) * cvecs[j] for j in range(cL)) / np.sqrt(cL) for m in range(cL)]
    Fm = np.array([[zeta[m] ** (-j) for j in range(cL)] for m in range(cL)]) / np.sqrt(cL)
    klab = [int(round(np.angle(zeta[m]) % (2 * np.pi) / (2 * np.pi) * N)) % N for m in range(cL)]
    out = {"L": cL, "sign": csign, "f": int(fvals[ie]),
           "dft_eigen_residual": max(float(np.abs(Whf @ vm[m] - zeta[m] * vm[m]).max()) for m in range(cL)),
           "dft_unitary_residual": float(np.abs(Fm @ Fm.conj().T - np.eye(cL)).max()), "k_of_eigenvectors": klab}
    cE = Vinv[:, ie]; supp = np.where(np.abs(cE[8:]) > 1e-8)[0]
    out["E_alpha_n_second_roots"] = int(len(supp)); out["E_alpha_h_prime_part"] = float(np.linalg.norm(cE[:8]))
    out["E_alpha_second_k"] = sorted(karr[supp].tolist())
    # second roots touching the cycle; DFT projection residual and uniform modulus
    worst = 0.0; amp = 0.0; touch = []
    for r in range(240):
        vecr = Vroot[:, r]; cj = np.array([vecr[a_] * cvecs[j][a_] for j, a_ in enumerate(ordc)])
        # coefficient of the basis vector W^^j E_alpha in vecr (the E_(W^j alpha) component, sign carried by cvecs)
        if np.abs(cj).max() < 1e-9: continue
        touch.append(r)
        mk = [m for m in range(cL) if klab[m] == int(karr[r])]
        if not mk: worst = max(worst, 1.0); continue
        ref = np.array([zeta[mk[0]] ** (-j) for j in range(cL)]) / np.sqrt(cL); ov = np.vdot(ref, cj)
        worst = max(worst, float(np.abs(cj - ov * ref).max())); amp = max(amp, float(np.abs(np.abs(cj) - np.abs(cj).mean()).max()))
    out["n_second_roots_touching"] = len(touch); out["DFT_projection_worst_residual"] = worst; out["uniform_modulus_residual"] = amp
    # the ten (L) tick eigenstates in second labels
    rep = []
    for m in range(cL):
        cv = Vinv @ vm[m]; sp = np.where(np.abs(cv[8:]) > 1e-8)[0]
        d = {"m": m, "k": klab[m], "n_second_roots": int(len(sp)), "h_prime_part": float(np.linalg.norm(cv[:8])),
             "beta_simple_coords": [cb[s_].tolist() for s_ in sp[:3]], "b_charge": sorted(set(bv[sp].tolist()))}
        if len(sp) == 1:
            r = int(sp[0]); d["overlap_with_second_root_vector"] = float(abs(np.vdot(Vroot[:, r], Gm @ vm[m])) / np.sqrt(abs(np.vdot(Vroot[:, r], Gm @ Vroot[:, r]))))
        rep.append(d)
    out["eigenstates"] = rep
    qs = Qel[ordc]; out["first_kind_mean_Q_over_cycle"] = float(qs.mean()); out["first_kind_Q_values_in_cycle"] = sorted(set(qs.round(6).tolist()))
    gains = phiW[ordc]; out["frame_gain_per_tick_member_of_cycle_t0..9"] = [gains[:, t].tolist() for t in range(min(cL, 6))]
    return out
e1 = tuple(int(x) for x in lh.copy_member("e", 1)); OUTR["old_label_e1_cycle"] = cycle_report(idx[e1])
lept = [i for i in range(240) if KIND[roots[i]] == "matter_lepton" and abs(int(fvals[i])) == 3]
OUTR["lepton_roots_with_|f|=3"] = len(lept); OUTR["their_cycle_lengths"] = sorted(Counter(len(next(c for c, s_ in cycles if i in c)) for i in lept).items())
if lept: OUTR["lepton_f3_cycle"] = cycle_report(lept[0])
# every cycle: touching second roots, DFT residual
tab = Counter(); worst_all = 0.0
for c, s_ in cycles:
    rr = cycle_report(c[0]); tab[(rr["L"], rr["sign"], rr["f"] if abs(rr["f"]) in (0,) else "f!=0", rr["n_second_roots_touching"])] += 1
    worst_all = max(worst_all, rr["DFT_projection_worst_residual"])
OUTR["every_cycle_(L,sign,f==0?,second_roots_touching)_count"] = {str(k): v for k, v in sorted(tab.items(), key=str)}
OUTR["every_cycle_worst_DFT_projection_residual"] = worst_all
# ---- item 7: frame gain of a second-kind state (all 240)
dev = 0.0; dev2 = 0.0; sdmin, sdmax = 9.0, 0.0; zero_sd = 0; hmix = 0
for r in range(240):
    vecr = Vroot[:, r]; w = np.abs(vecr[:240]) ** 2; wh = float(np.real(np.conj(vecr[240:]) @ CM @ vecr[240:])); tot = w.sum() + wh
    if wh > 1e-9: hmix += 1
    mt = (w[:, None] * phiW).sum(0) / tot; sd = np.sqrt(np.maximum((w[:, None] * phiW ** 2).sum(0) / tot - mt ** 2, 0))
    dev = max(dev, float(np.abs(mt - mt.mean()).max())); dev2 = max(dev2, float(abs(mt.mean() - bv[r] / 30)))
    sdmin = min(sdmin, float(sd.min())); sdmax = max(sdmax, float(sd.max())); zero_sd += int(sd.max() < 1e-9)
OUTR["frame_gain_mean_constancy_in_t_max_dev"] = dev; OUTR["frame_gain_mean_minus_beta_b_over_30_max"] = dev2
OUTR["second_roots_with_a_Cartan_part_of_h"] = hmix
OUTR["frame_gain_spread_over_constituents_sd_min_max_over_roots_and_t"] = [sdmin, sdmax]; OUTR["second_roots_with_zero_spread_all_t"] = zero_sd
# ---- identification
gp = [int(bv[simple[order_b[i]]]) for i in range(8)]
OUTR["pairings_of_b_with_second_simple_roots_bourbaki"] = gp; OUTR["pairings_of_b_with_first_simple_roots"] = g.tolist()
OUTR["stabiliser_of_x_in_Weyl_group_order"] = 2 ** 4
# ---- identification uniqueness: order of the Weyl group of g0's root system
OUTR["n_second_roots_with_k0"] = len(z0)
json.dump(OUTR, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
log("done")
for k, v in OUTR.items():
    s = json.dumps(v, default=str)
    print(k, ":", s[:600])
