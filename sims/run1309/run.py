"""Run 1309: handed matter, the rest of the gray circles MAT-108 (local count as a Wilson term),
MAT-109 (pions as the lock's ripples, 6-3=3), MAT-110 (triple helix), MAT-111 (confinement as bookkeeping).
numpy + scipy (linprog, least_squares); fixed seeds are settings. Writes results.json."""
import json, itertools, math
import numpy as np
from scipy.optimize import linprog, least_squares

R = {}
rng = np.random.default_rng(0)

# ------------------------------------------------------------------ A. MAT-108
# A0: old run 602, reread: d = (1 - cx cy cz)/2 at its points; its bound-mode test with W = 2 r d, r = 1.
def d602(k):
    return (1 - np.prod(np.cos(k))) / 2
pts = {"0": (0, 0, 0), "doubler(pi/2)^3": (np.pi/2,)*3, "(pi,0,0)": (np.pi, 0, 0), "(-pi/2)^3": (-np.pi/2,)*3}
R["A0_d602"] = {n: float(d602(np.array(p))) for n, p in pts.items()}
def bound(m0, W):
    a = abs(1 - (m0 + W)); b = abs(1 - (-m0 + W)); return bool(a < 1 and b > 1)
R["A0_bound_602"] = {str(m0): {"particle": bound(m0, 0.0), "doubler_W=1": bound(m0, 2*0.5)} for m0 in [0.1, 0.5, 0.9, 1.5]}

# A1: the local counts. Hops of the body-centred net; g(theta) = what one neighbour pair gives for a wave of phase step theta.
HOPS = np.array([(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)], float)
def wrap(t):
    return (t + np.pi) % (2*np.pi) - np.pi
def g_share(t):    # amplitude: share of the difference in an event of two, squares as shares
    return np.sin(t/2)**2
def g_bits(t):     # whole bits (square wave, half on half off), mean over starts (phase): disagreeing share
    return np.abs(wrap(t))/np.pi
def duty_mismatch(t, p):  # square wave with share p of ones, mean over starts: P(b != b') = 2*min(s,p,1-p) for s = |t|/2pi (arc shift)
    s = np.abs(wrap(t))/(2*np.pi)
    return 2*np.minimum(np.minimum(s, p), 1-p)  # valid for s<=1/2, p<=1/2 and also for p>1/2 by symmetry
def H2(x):
    x = np.clip(x, 1e-300, None)
    return -x*np.log2(x)
def g_heat(t):     # heat (bits) of a NOR of the two neighbouring bits of the square wave, mean over starts
    s = np.abs(wrap(t))/(2*np.pi)          # P(01)=P(10)=s, P(00)=P(11)=1/2-s
    Hin = 2*H2(s) + 2*H2(0.5-s)
    p1 = 0.5 - s                            # NOR=1 only for (0,0)
    Hout = H2(p1) + H2(1-p1)
    return Hin - Hout
def f_of(g, k, hops=HOPS):
    k = np.array(k, float)
    return float(np.mean([g(float(k @ h)) for h in hops]))
GS = {"share_sin2": g_share, "bits_halfduty": g_bits,
      "bits_duty_1/3": lambda t: duty_mismatch(t, 1/3), "NOR_heat_bits": g_heat}
tab = {}
for name, g in GS.items():
    tab[name] = {pn: f_of(g, p) for pn, p in pts.items()}
    # small-momentum exponent along a fixed direction
    dirv = np.array([1.0, 0.7, 0.3]); dirv /= np.linalg.norm(dirv)
    k1, k2 = 0.004*dirv, 0.008*dirv
    f1, f2 = f_of(g, k1), f_of(g, k2)
    tab[name]["local_exponent_a_in_f~|k|^a (k=0.004..0.008)"] = float(np.log(f2/f1)/np.log(2))
    tab[name]["f(k=0.02 axis)"] = f_of(g, (0.02, 0, 0))
R["A1_counts_table"] = tab
# on the cubic net (six hops) the corners of the zone, bits
CUB = np.array([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)], float)
R["A1_cubic_net_bits_corners"] = {n: f_of(g_bits, p, CUB) for n, p in
                                   {"(pi,0,0)": (np.pi,0,0), "(pi,pi,0)": (np.pi,np.pi,0), "(pi,pi,pi)": (np.pi,)*3, "0": (0,0,0)}.items()}
R["A1_cubic_net_share_corners"] = {n: f_of(g_share, p, CUB) for n, p in
                                   {"(pi,0,0)": (np.pi,0,0), "(pi,pi,0)": (np.pi,np.pi,0), "(pi,pi,pi)": (np.pi,)*3}.items()}

# A2: the literal count: bits on the body-centred sites of a periodic box (side 48), phases averaged, neighbours counted.
L = 48
idx = np.arange(L)
X, Y, Z = np.meshgrid(idx, idx, idx, indexing="ij")
par = ((X % 2) == (Y % 2)) & ((Y % 2) == (Z % 2))
def box_count(n, nph=24):
    k = 2*np.pi*np.array(n)/L
    tot = 0.0
    for ph in (np.arange(nph) + 0.37)/nph*2*np.pi:       # phases: a fixed grid of starts
        b = (np.cos(k[0]*X + k[1]*Y + k[2]*Z + ph) >= 0)
        dis = 0
        for h in HOPS.astype(int):
            bn = np.roll(np.roll(np.roll(b, -h[0], 0), -h[1], 1), -h[2], 2)
            dis += (b != bn)[par].mean()
        tot += dis/8
    return tot/nph
box = {}
for n in [(0,0,0), (12,12,12), (24,0,0), (4,0,0), (8,0,0), (16,0,0), (5,7,11), (6,6,6)]:
    k = 2*np.pi*np.array(n)/L
    box[str(n)] = {"literal_bit_count": float(box_count(n)), "formula_bits": f_of(g_bits, k), "formula_share": f_of(g_share, k)}
R["A2_box_count"] = box

# A3: what the term does to the particle at small momentum: E^2 = kappa^2 + (m + c f(k))^2, doubler value of c f fixed to 1/2.
def disp_dev(g, m, kap):
    fd = f_of(g, pts["doubler(pi/2)^3"])
    c = 0.5/fd
    f = f_of(g, (kap, 0, 0))
    E = np.sqrt(kap**2 + (m + c*f)**2); E0 = np.sqrt(kap**2 + m**2)
    return float((E-E0)/E0)
R["A3_particle_law_deviation_m0.1"] = {name: {str(kp): disp_dev(g, 0.1, kp) for kp in (0.01, 0.02, 0.05, 0.1)} for name, g in GS.items()}
R["A3_note"] = "c = 0.5/f(doubler): the coefficient that gives every count the same doubler value 1/2 is an extra put-in for the heat and the duty-1/3 counts"

# A4: no stationary pattern of whole bits has the share sin^2 at two distances (Hamming triangle), checked three ways.
th = np.linspace(1e-4, np.pi, 20001)
viol_share = (g_share(2*th) > 2*g_share(th) + 1e-12)
viol_bits = (g_bits(2*th) > 2*g_bits(th) + 1e-12)
R["A4_triangle_scan"] = {"theta grid points": int(th.size),
                         "share sin^2: D(2t) > 2 D(t) at": int(viol_share.sum()),
                         "largest theta violating": float(th[viol_share].max()),
                         "bits |t|/pi: violations": int(viol_bits.sum())}
# all bit patterns on a ring of n = 12 (4096), all mixtures (a linear programme): can the mean over starts of whole bits
# have disagreement D(a) = sin^2(pi a / n) at a = 1..6 (a plane wave of one turn round the ring)?
n = 12
pats = np.array(list(itertools.product([0, 1], repeat=n)))
Dm = np.zeros((pats.shape[0], n//2))
for a in range(1, n//2 + 1):
    Dm[:, a-1] = (pats != np.roll(pats, -a, axis=1)).mean(axis=1)
target = np.sin(np.pi*np.arange(1, n//2 + 1)/n)**2
# minimise t s.t. |sum_p w_p D_p(a) - target(a)| <= t, w >= 0, sum w = 1
nP = pats.shape[0]; m = n//2
c = np.zeros(nP + 1); c[-1] = 1
A = []; bub = []
for a in range(m):
    A.append(np.concatenate([Dm[:, a], [-1]])); bub.append(target[a])
    A.append(np.concatenate([-Dm[:, a], [-1]])); bub.append(-target[a])
res = linprog(c, A_ub=np.array(A), b_ub=np.array(bub),
              A_eq=np.concatenate([np.ones(nP), [0]])[None, :], b_eq=[1], bounds=[(0, None)]*(nP+1), method="highs")
R["A4_LP_ring12"] = {"patterns": int(nP), "target D(a)=sin^2(pi a/12), a=1..6": target.round(4).tolist(),
                     "best max deviation over all mixtures of all patterns": float(res.x[-1]),
                     "status": res.message}
# same test for the half-duty square wave itself (its own D): feasible with zero deviation
tb = np.array([abs(((a + n/2) % n) - n/2) for a in range(1, n//2 + 1)])/(n/2)   # |theta|/pi, theta=2 pi a/n
res2 = linprog(c, A_ub=np.array([np.concatenate([Dm[:, a], [-1]]) for a in range(m)] + [np.concatenate([-Dm[:, a], [-1]]) for a in range(m)]),
               b_ub=np.concatenate([tb, -tb]), A_eq=np.concatenate([np.ones(nP), [0]])[None, :], b_eq=[1],
               bounds=[(0, None)]*(nP+1), method="highs")
R["A4_LP_ring12_triangle_target"] = {"target |t|/pi": tb.round(4).tolist(), "best max deviation": float(res2.x[-1])}

# ------------------------------------------------------------------ B. MAT-109
def quat_mul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return np.array([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0])
IM = [np.array(v, float) for v in [(0,1,0,0), (0,0,1,0), (0,0,0,1)]]
def lock_rank(x0):
    cols = [quat_mul(a, x0) for a in IM] + [-quat_mul(x0, b) for b in IM]   # delta x = a x - x b
    M = np.array(cols).T
    return int(np.linalg.matrix_rank(M, tol=1e-10))
R["B_quaternion_pair_orbit_dim"] = {"x0 = 1 (unit)": lock_rank(np.array([1.,0,0,0])),
                                    "x0 = 0.3+0.2i-0.5j+0.1k": lock_rank(np.array([.3,.2,-.5,.1])),
                                    "x0 = 0 (no lock)": lock_rank(np.zeros(4)),
                                    "generators": 6, "stabiliser dim of x0=1 (6 - rank)": 6 - lock_rank(np.array([1.,0,0,0]))}
def gell_basis(n):   # traceless hermitian basis
    B = []
    for i in range(n):
        for j in range(i+1, n):
            M = np.zeros((n, n), complex); M[i, j] = M[j, i] = 1; B.append(M)
            M = np.zeros((n, n), complex); M[i, j] = -1j; M[j, i] = 1j; B.append(M)
    for i in range(n-1):
        M = np.zeros((n, n), complex); M[i, i] = 1; M[i+1, i+1] = -1; B.append(M)
    return B
def orbit_dim(n):  # SU(n) x SU(n) acting M -> L M R^dagger, vev = identity
    B = gell_basis(n); I = np.eye(n)
    cols = []
    for T in B:
        cols.append((1j*T @ I).ravel()); cols.append((-1j*I @ T).ravel())
    V = np.array(cols).T
    V = np.concatenate([V.real, V.imag], axis=0)
    return int(np.linalg.matrix_rank(V, tol=1e-10)), 2*len(B)
R["B_SUn_x_SUn_orbit_dim"] = {str(n): {"orbit(=Goldstones)": orbit_dim(n)[0], "generators": orbit_dim(n)[1]} for n in (2, 3, 4)}

# ------------------------------------------------------------------ C. MAT-110
w = np.exp(2j*np.pi/3)
R["C_cube_roots_sum"] = float(abs(1 + w + w**2))
# three unit phasors summing to zero: scan all pairs of phases on a 0.1 degree grid
g1 = np.deg2rad(np.arange(0, 360, 0.1))
S = np.abs(1 + np.exp(1j*g1)[:, None] + np.exp(1j*g1)[None, :])
ii, jj = np.where(S < 2e-3)
R["C_unit_sum_zero_scan"] = {"grid_pairs": int(S.size), "solutions (deg)": sorted({(round(float(np.rad2deg(g1[i])), 1), round(float(np.rad2deg(g1[j])), 1)) for i, j in zip(ii, jj)})}
# the singlet
eps = np.zeros((3, 3, 3))
for p in itertools.permutations(range(3)):
    eps[p] = np.linalg.det(np.eye(3)[list(p)])
psi = eps/np.sqrt(6)
def ent(psi_nd, A):    # entropy (bits) of subset A of the legs
    nleg = psi_nd.ndim
    Bc = [i for i in range(nleg) if i not in A]
    M = np.transpose(psi_nd, list(A) + Bc).reshape(int(np.prod([psi_nd.shape[i] for i in A])), -1)
    s = np.linalg.svd(M, compute_uv=False)**2; s = s[s > 1e-14]
    return float(-(s*np.log2(s)).sum())
R["C_baryon_singlet_entropy"] = {"one strand": ent(psi, [0]), "two strands": ent(psi, [0, 1]), "log2 3": math.log2(3)}
# 9 = 3 x 3bar, less the singlet: the 8
R["C_gluon_count"] = {"3x3bar": 9, "traceless hermitian dim (rank)": len(gell_basis(3))}
# trits in whole bits: least b with 2^b >= 3^n, exact integers
rat = {}
for n in (1, 2, 3, 5, 10, 20, 40, 100, 400):
    b = (3**n - 1).bit_length()          # least b with 2^b >= 3^n
    rat[str(n)] = {"bits": b, "bits per trit": b/n}
R["C_bits_per_trit"] = rat
R["C_log2_3"] = math.log2(3)
# run 82 reread: three fermion slots, charge = filled/3, slot-mixing symmetry
I2 = np.eye(2); X = np.array([[0, 1], [1, 0]], complex); Yp = np.array([[0, -1j], [1j, 0]]); Zp = np.diag([1., -1]).astype(complex)
def kron(*m):
    r = np.array([[1.+0j]])
    for x in m: r = np.kron(r, x)
    return r
G = [kron(X, I2, I2), kron(Yp, I2, I2), kron(Zp, X, I2), kron(Zp, Yp, I2), kron(Zp, Zp, X), kron(Zp, Zp, Yp)]
a_ = [(G[2*i] + 1j*G[2*i+1])/2 for i in range(3)]; ad = [x.conj().T for x in a_]
ok = all(np.allclose(a_[i]@ad[j] + ad[j]@a_[i], np.eye(8)*(i == j)) for i in range(3) for j in range(3))
N = sum(ad[i]@a_[i] for i in range(3))
vals, counts = np.unique(np.round(np.linalg.eigvalsh(N/3), 6), return_counts=True)
mix = [ad[i]@a_[j] for i in range(3) for j in range(3)]
herm = []
for M in mix: herm += [M + M.conj().T, 1j*(M - M.conj().T)]
V = np.array([h.ravel() for h in herm]).T
dim = int(np.linalg.matrix_rank(np.concatenate([V.real, V.imag]), tol=1e-8))
tl = [h - np.trace(h@N)/np.trace(N@N)*N for h in herm]
Vt = np.array([h.ravel() for h in tl]).T
dimtl = int(np.linalg.matrix_rank(np.concatenate([Vt.real, Vt.imag]), tol=1e-8))
R["C_run82_reread"] = {"slots are fermion modes": bool(ok), "charge values x multiplicity": {f"{v:.3f}": int(c_) for v, c_ in zip(vals, counts)},
                       "slot-mixing symmetry real dim": dim, "without the count": dimtl,
                       "commutes with charge": bool(all(np.allclose(h@(N/3) - (N/3)@h, 0) for h in herm))}
# run 96 reread: the six automorphisms of the sixteen-component Cayley-Dickson algebra (given parameters), closure; and the search, 40 starts, seed 0
def cd(a, b):
    n = len(a)
    if n == 1: return a*b
    h = n//2; a1, a2, b1, b2 = a[:h], a[h:], b[:h], b[h:]
    cj = lambda x: np.concatenate([x[:1], -x[1:]])
    return np.concatenate([cd(a1, b1) - cd(cj(b2), a2), cd(b2, a1) + cd(a2, cj(b1))])
E = np.eye(16); Cs = np.array([[cd(E[i], E[j]) for j in range(16)] for i in range(16)])
def T_of(p):
    a1, a2, b11, b12, b21, b22 = p
    T = np.zeros((16, 16)); T[0, 0] = 1; T[0, 8] = a1; T[8, 8] = a2
    for k in range(1, 8): T[k, k] = b11; T[8+k, k] = b21; T[k, 8+k] = b12; T[8+k, 8+k] = b22
    return T
def resid(p):
    T = T_of(p)
    return (np.einsum('ijk,lk->ijl', Cs, T) - np.einsum('ai,bj,abl->ijl', T, T, Cs)).ravel()
s3 = np.sqrt(3)/2
gens = [T_of([0,1,1,0,0,1]), T_of([0,1,-.5,-s3,s3,-.5]), T_of([0,1,-.5,s3,-s3,-.5]), T_of([0,-1,1,0,0,-1]), T_of([0,-1,-.5,s3,s3,.5])]
gens.append(gens[3]@gens[1])
isaut = [bool(np.abs(resid_T).max() < 1e-12) for resid_T in
         [(np.einsum('ijk,lk->ijl', Cs, T) - np.einsum('ai,bj,abl->ijl', T, T, Cs)) for T in gens]]
closed = all(any(np.allclose(A_@B_, C_, atol=1e-9) for C_ in gens) for A_ in gens for B_ in gens)
orders = [next((k for k in range(1, 13) if np.allclose(np.linalg.matrix_power(T, k), np.eye(16), atol=1e-9)), None) for T in gens]
sols = []
r2 = np.random.default_rng(0)
for _ in range(40):
    r = least_squares(resid, r2.uniform(-1.5, 1.5, 6), xtol=1e-13, ftol=1e-13, gtol=1e-13)
    if np.linalg.norm(r.fun) < 1e-7:
        p = np.round(r.x, 5)
        if not any(np.allclose(p, q, atol=1e-4) for q in sols): sols.append(p)
R["C_run96_reread"] = {"six given are automorphisms": isaut, "orders": orders, "closed (S3)": bool(closed),
                       "search 40 starts seed 0: distinct solutions found": len(sols),
                       "solutions": [s.tolist() for s in sols]}
# the angle between the two order-3 elements' action on the (Im a, Im b) plane: cos
R["C_run96_rotation_cos"] = float(gens[1][1, 1])

# ------------------------------------------------------------------ D. MAT-111
# legs: 0,1,2 = baryon strands (eps), 3 = quark, 4 = antiquark of a pair made as a colour singlet.
delta = np.eye(3)/np.sqrt(3)
Bar = np.einsum('abc,de->abcde', eps/np.sqrt(6), delta)
Sx = {}
for A in [[0], [0, 1], [2], [2, 4], [3], [3, 4], [0, 1, 2], [0, 1, 3], [2, 4, 0], [0, 3], [0, 1, 4]]:
    Sx[str(A)] = ent(Bar, A)
R["D_cut_entropies_baryon_x_pair"] = Sx
# recoupling: overlap of eps123 x delta45 with eps124 x delta35 (the pair's quark joins strands 1,2; strand 3 pairs with the antiquark)
Bar2 = np.einsum('abd,ce->abcde', eps/np.sqrt(6), delta)
ov = float(np.sum(Bar*Bar2))
R["D_recoupling_overlap"] = {"overlap": ov, "probability both pieces colourless": ov**2, "rest (pieces carry colour, 8 x 8)": 1 - ov**2}
# the 5-strand singlet space: how many singlets (invariant vectors) in 3x3x3x3x3bar : count by the characters on the diagonal torus + Weyl, as a dimension check
# (dimension of the space of SU(3)-invariant tensors, from the Haar average of the character)
rg = np.random.default_rng(1)
def haar_su3():
    Z = rg.normal(size=(3, 3)) + 1j*rg.normal(size=(3, 3)); Q, Rr = np.linalg.qr(Z)
    Q = Q @ np.diag(np.diag(Rr)/abs(np.diag(Rr))); Q /= np.linalg.det(Q)**(1/3); return Q
tr = [np.trace(haar_su3()) for _ in range(200000)]
est = np.mean([(t**4*np.conj(t)).real for t in tr])
R["D_singlets_in_3^4x3bar (Haar mean of chi^4 conj chi, 2e5 draws, seed 1)"] = float(est)

# ------------------------------------------------------------------ out
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.floating, float)): return float(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    return o
json.dump(clean(R), open("<local-path>", "w"), indent=1)
print(json.dumps(clean(R), indent=1))
