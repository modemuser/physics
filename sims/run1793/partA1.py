"""Run 1793 part A1: the quarter turn of time J = A(-A^2)^(-1/2), A = (V - V^T)/2, for a real orthogonal step V.
(1) the scattering walk on the tetrahedral net (Z^3 mod N, four links a place), real in position space;
(2) the scattering walk on a random 4-regular net (no lattice);
(3) the series J = (2/pi) sum_{n odd} (V^n - V^-n)/n (discrete Hilbert transform in time);
(4) translations: commute with J; on each real eigenplane the translation turns by the same J.
Floating point; identities at 1e-12 are reported as exact-in-structure."""
import numpy as np, json, itertools
rng = np.random.default_rng(1793)
out = {}; lines = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); lines.append(s)

def quarter_turn(V, tol=1e-6):
    A = (V - V.T)/2
    w, U = np.linalg.eigh(-A@A)                 # sin^2 of the eigenphases
    s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    Pinv = (U[:, keep]*(1/s[keep]))@U[:, keep].T
    P = U[:, keep]@U[:, keep].T
    return A@Pinv, P, int((~keep).sum())

def checks(name, V, extra=()):
    n = V.shape[0]
    J, P, k0 = quarter_turn(V)
    r = dict(dim=n, ker=k0,
             orth=float(np.abs(V@V.T - np.eye(n)).max()),
             J2=float(np.abs(J@J + P).max()), Jt=float(np.abs(J + J.T).max()),
             JV=float(np.abs(J@V - V@J).max()))
    # V = cos(Theta) + J sin(Theta) with Theta in (0, pi): i.e. J's sense is the sense of turning of time
    C = (V + V.T)/2
    # on the range of P: V P = (C + J |sin|) P  with |sin| = sqrt(-A^2)
    w, U = np.linalg.eigh(-((V - V.T)/2)@((V - V.T)/2)); sabs = (U*np.sqrt(np.clip(w, 0, None)))@U.T
    r['V_eq_cos_plus_J_sin'] = float(np.abs((V - C - J@sabs)@P).max())
    for nm, T in extra:
        r['comm_' + nm] = float(np.abs(J@T - T@J).max())
    say(f"{name}: dim {n}, eigenvalues +-1 (kernel) {k0}; |VV^T-1| {r['orth']:.1e}; |J^2+P| {r['J2']:.1e}; |J+J^T| {r['Jt']:.1e};"
        f" |[J,V]| {r['JV']:.1e}; |V-(cos+J|sin|)| on range {r['V_eq_cos_plus_J_sin']:.1e}; " +
        "; ".join(f"|[J,{nm}]| {r['comm_'+nm]:.1e}" for nm, _ in extra))
    return J, P, r

# ---------- (1) scattering walk on the tetrahedral net, Z^3 mod N (N even), real in position space
N = 4
S = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
sites = list(itertools.product(range(N), repeat=3)); idx = {x: i for i, x in enumerate(sites)}
ns = len(sites); d = 4
G = 2/d*np.ones((d, d)) - np.eye(d)                      # Grover coin, real orthogonal
def lin(i, j): return 4*i + j
V1 = np.zeros((4*ns, 4*ns))
for x in sites:
    for j in range(4):
        y = tuple((np.array(x) + S[j]) % N)
        for l in range(4):
            V1[lin(idx[y], j), lin(idx[x], l)] += G[j, l]
def transl(a):
    T = np.zeros((4*ns, 4*ns))
    for x in sites:
        y = tuple((np.array(x) + np.array(a)) % N)
        for j in range(4): T[lin(idx[y], j), lin(idx[x], j)] = 1
    return T
Tx, Ty, Tz = transl((1, 0, 0)), transl((0, 1, 0)), transl((0, 0, 1))
# a label-wise operator that does not commute with the step: a turn of the link labels (swap links 0,1)
Pl = np.eye(4); Pl[[0, 1]] = Pl[[1, 0]]; Lab = np.kron(np.eye(ns), Pl)
# a symmetry of the step: the same relabelling combined with the matching reflection of the net? (not used); a label-wise op that commutes: Grover coin itself
CoinOp = np.kron(np.eye(ns), G)
J1, P1, r1 = checks("scattering walk, tetrahedral net N=4", V1, [("Tx", Tx), ("Ty", Ty), ("Tz", Tz), ("label swap", Lab), ("coin (label-wise)", CoinOp)])
out['scatter_lattice'] = r1
# eigenvalues +-1: count (flat bands / static modes)
ev = np.linalg.eigvals(V1)
say("   eigenvalue +1 count", int(np.sum(np.abs(ev - 1) < 1e-8)), " -1 count", int(np.sum(np.abs(ev + 1) < 1e-8)))
# translation on a real eigenplane: pick joint eigenvectors of V1 and Tx (complex), check Tx acts as exp(+-J k) on the real plane
w, U = np.linalg.eig(V1 + 0.1234*Tx + 0.0371*Ty + 0.0123*Tz)  # generic combination splits degeneracies
bad = 0; tested = 0
for i in range(len(w)):
    v = U[:, i]; lam = np.vdot(v, V1@v)/np.vdot(v, v)
    if abs(np.sin(np.angle(lam))) < 1e-6: continue
    a, b = v.real, v.imag
    Bp = np.linalg.qr(np.c_[a, b])[0]
    if np.linalg.matrix_rank(np.c_[a, b], 1e-8) < 2: continue
    tx = np.vdot(v, Tx@v)/np.vdot(v, v); kx = np.angle(tx)
    # on this plane: J is a rotation generator; Tx restricted should be cos kx + sin kx * (sigma) J  with sigma = +-1 fixed by the frequency sign
    Jp = Bp.T@J1@Bp; Tp = Bp.T@Tx@Bp; Vp = Bp.T@V1@Bp
    th = np.angle(lam)
    sgn_t = np.sign(np.sin(th))
    ok1 = np.abs(Tp - (np.cos(kx)*np.eye(2) + np.sin(kx)*sgn_t*(-1)*Jp)).max()
    ok2 = np.abs(Tp - (np.cos(kx)*np.eye(2) + np.sin(kx)*sgn_t*(+1)*Jp)).max()
    tested += 1; bad += int(min(ok1, ok2) > 1e-8)
say(f"   translations on real eigenplanes: {tested} planes tested, Tx = cos k + sin k (+-J) fails on {bad}")
out['scatter_lattice']['planes_tested'] = tested; out['scatter_lattice']['planes_bad'] = bad

# ---------- (2) scattering walk on a random 4-regular net (configuration model, retry until simple)
def random_regular(nv, d, rng):
    while True:
        stubs = np.repeat(np.arange(nv), d); rng.shuffle(stubs)
        e = stubs.reshape(-1, 2)
        if np.any(e[:, 0] == e[:, 1]): continue
        es = set(tuple(sorted(x)) for x in e)
        if len(es) == len(e): return [tuple(x) for x in e]
nv = 40; E = random_regular(nv, 4, rng)
arcs = [(u, v) for (u, v) in E] + [(v, u) for (u, v) in E]; aid = {a: i for i, a in enumerate(arcs)}
nb = {v: [] for v in range(nv)}
for (u, v) in E: nb[u].append(v); nb[v].append(u)
V2 = np.zeros((len(arcs), len(arcs)))
for v in range(nv):
    for u in nb[v]:
        for w_ in nb[v]:
            V2[aid[(v, w_)], aid[(u, v)]] += 2/4 - (1 if w_ == u else 0)
J2_, P2, r2 = checks("scattering walk, random 4-regular net, 40 places", V2)
out['scatter_random_net'] = r2
ev2 = np.linalg.eigvals(V2)
say("   eigenvalue +1 count", int(np.sum(np.abs(ev2 - 1) < 1e-8)), " -1 count", int(np.sum(np.abs(ev2 + 1) < 1e-8)))

# ---------- (3) the series in whole ticks: J_M = (2/pi) sum_{n odd <= M} (V^n - V^-n)/n
def series(V, M):
    Vn = V.copy(); Vi = V.T.copy(); Vsq = V@V; Visq = V.T@V.T
    Js = np.zeros_like(V); n = 1
    while n <= M:
        Js += (Vn - Vi)/n; Vn = Vn@Vsq; Vi = Vi@Visq; n += 2
    return 2/np.pi*Js
for M in (11, 101, 1001, 10001):
    Js = series(V2, M)
    err = np.linalg.norm(Js - J2_, 2)
    # error away from frequencies near 0, pi: restrict to eigenplanes with |sin| > 0.2
    A = (V2 - V2.T)/2; w, U = np.linalg.eigh(-A@A); far = U[:, np.sqrt(np.clip(w, 0, None)) > 0.2]; Pf = far@far.T
    errf = np.linalg.norm((Js - J2_)@Pf, 2)
    say(f"   series to n = {M}: operator-norm error {err:.3e}; on planes with |sin Theta| > 0.2: {errf:.3e}")
    out.setdefault('series', []).append(dict(M=M, err=float(err), err_far=float(errf)))
# on the kernel (Theta = 0, pi) the series gives 0 exactly:
ker = U[:, np.sqrt(np.clip(w, 0, None)) < 1e-9]
say("   series on the kernel (frequencies 0 and pi):", float(np.abs(series(V2, 101)@ker).max()) if ker.size else "no kernel")

# ---------- (4) uniqueness: the commuting, orthogonal complex structures with V = exp(J Theta), Theta in (0,pi)
# For a 2-plane rotating by Theta in (0,pi) the only orthogonal complex structures commuting with it are +-J; the sign is fixed by Theta>0.
say("   uniqueness (by hand): on a real eigenplane turning by Theta in (0,pi) the commuting orthogonal complex structures are +-J;"
    " Theta>0 picks +J; on a degenerate eigenspace any commuting complex structure with V = cos + J' |sin| equals J (J' = (V - cos)/|sin|).")
json.dump(out, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(lines) + "\n")
