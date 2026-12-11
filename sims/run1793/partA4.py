"""Run 1793 part A4.
(i)  one time against two: two walkers (scattering walk on a small random 4-regular net, real fields), joint step V1 x V2:
     the joint quarter turn J_pair equals J1 x 1 = 1 x J2 on the identified sector; on the other sector sgn(Th1 - Th2) J1 x 1.
     With lapses N1, N2 (V^N by the functional calculus): the same, as long as no frequency passes pi.
(ii) the massive pair: the antilinear A' = (S K) conj (run 1741) on a set of momenta closed under k -> -k, realified:
     A' commutes with the step and with J_time, anticommutes with the put-in scalar I_c, A'^2 = -1:
     a quaternionic structure for I_c, a plain (J-linear) symmetry for J_time.
(iii) the chi's phase (right turns) on the light band of a cube axis against J_time."""
import sys, json
import numpy as np
from scipy.linalg import expm, logm
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
lines = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); lines.append(s)
def qt(V, tol=1e-6):
    A = (V - V.T)/2; w, U = np.linalg.eigh(-A@A); s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    return A@((U[:, keep]*(1/s[keep]))@U[:, keep].T), U[:, keep]@U[:, keep].T
n = lambda M: float(np.abs(M).max())
rng = np.random.default_rng(17930)

# ---------- (i)
def random_regular(nv, d):
    while True:
        stubs = np.repeat(np.arange(nv), d); rng.shuffle(stubs); e = stubs.reshape(-1, 2)
        if np.any(e[:, 0] == e[:, 1]): continue
        if len(set(tuple(sorted(x)) for x in e)) == len(e): return [tuple(x) for x in e]
def grover(nv):
    E = random_regular(nv, 4); arcs = E + [(v, u) for (u, v) in E]; aid = {a: i for i, a in enumerate(arcs)}
    nb = {v: [] for v in range(nv)}
    for (u, v) in E: nb[u].append(v); nb[v].append(u)
    V = np.zeros((len(arcs), len(arcs)))
    for v in range(nv):
        for u in nb[v]:
            for w_ in nb[v]: V[aid[(v, w_)], aid[(u, v)]] += 0.5 - (1 if w_ == u else 0)
    return V
def power(V, N):
    """V^N by the functional calculus on the real orthogonal V (principal log), real result"""
    L = logm(V)
    return np.real(expm(N*np.real(L)))
say("=== (i) one time: the joint step's quarter turn on two walkers (real fields on two random 4-regular nets, 8 places each) ===")
for (N1, N2) in [(1, 1), (1, 0.5), (0.7, 0.3)]:
    V1 = grover(8); V2 = grover(8)
    # avoid eigenvalue -1 for logm: perturb nothing; use the turning part only
    if (N1, N2) != (1, 1):
        # a lapse: frequencies times N (functional calculus on each eigenplane); build from the eigen-decomposition
        def lapse(V, N):
            w, U = np.linalg.eig(V); th = np.angle(w)
            M = U@np.diag(np.exp(1j*N*th))@np.linalg.inv(U)
            return np.real(M)
        V1 = lapse(V1, N1); V2 = lapse(V2, N2)
    J1, P1 = qt(V1); J2, P2 = qt(V2)
    d1, d2 = V1.shape[0], V2.shape[0]
    Vp = np.kron(V1, V2); Jp, Pp = qt(Vp)
    J1x = np.kron(J1, np.eye(d2)); xJ2 = np.kron(np.eye(d1), J2); PP = np.kron(P1, P2)
    Pid = PP@(np.eye(d1*d2) - J1x@xJ2)/2@PP      # identified sector: J1 x J2 = -1 ;  (J1 x J2)^2 = 1 on PP
    Pan = PP@(np.eye(d1*d2) + J1x@xJ2)/2@PP
    e_id = n((Jp - J1x)@Pid); e_id2 = n((Jp - xJ2)@Pid)
    # anti sector: J_pair = sgn(Th1 - Th2) J1 x 1 : build sgn via functional calculus: on anti sector, (J1x) applied with frequency difference
    # check: Jp commutes with J1x and (Jp J1x)^2 = 1 on the turning part of the anti sector
    Q = Pan@Pp
    e_an = n((Jp@J1x@Jp@J1x - np.eye(d1*d2))@Q) if np.trace(Q) > 0.5 else 0.0
    say(f" lapses N1={N1}, N2={N2}: dims {d1}x{d2}; |J_pair - J1x1| on identified {e_id:.1e}, |J_pair - 1xJ2| on identified {e_id2:.1e};"
        f" anti sector: (J_pair (J1x1))^2 = 1 to {e_an:.1e} (so J_pair = +-J1x1 there, by the sign of Th1 - Th2)")
    # count of anti-sector states where J_pair = +J1 vs -J1 (sign of Th1-Th2)
    if np.trace(Q) > 0.5:
        M = (Jp@J1x)@Q; w = np.linalg.eigvalsh((M + M.T)/2)
        say(f"    anti sector, turning part: J_pair = +J1 on {int(np.sum(w < -0.5))} dims, = -J1 on {int(np.sum(w > 0.5))} dims;"
            f" non-turning part of the anti sector (Th1 = Th2): {int(round(np.trace(Pan) - np.trace(Q)))} dims")

# ---------- (ii) the massive pair: A' and the two i's
say("\n=== (ii) the massive pair W = (cos m - i sin m X) U0(k): the put-in I_c against J_time ===")
import common as C41
Sg = np.kron(np.eye(2), C41.S8); SK = Sg@C41.Kr; Xs = C41.Xs
m = 0.7; c_, s_ = np.cos(m), np.sin(m)
KS = [rng.uniform(-2.5, 2.5, 3) for _ in range(4)]; KS = KS + [-k for k in KS]
nk = len(KS); dimc = 16*nk
Wc = np.zeros((dimc, dimc), complex)
for i, k in enumerate(KS): Wc[16*i:16*i+16, 16*i:16*i+16] = (c_*np.eye(16) - 1j*s_*Xs)@C41.U0(k)
def realify(M): return np.block([[M.real, -M.imag], [M.imag, M.real]])
Wr = realify(Wc); Ic = realify(1j*np.eye(dimc))
# A' psi(k) = SK conj(psi(-k)) : realified: conj = diag(1, -1); then the k -> -k permutation and SK
Perm = np.zeros((nk, nk)); half = nk//2
for i in range(half): Perm[i, i+half] = 1; Perm[i+half, i] = 1
Mk = np.kron(Perm, SK)
conj = np.block([[np.eye(dimc), np.zeros((dimc, dimc))], [np.zeros((dimc, dimc)), -np.eye(dimc)]])
Ap = realify(Mk.astype(complex))@conj
Jt, Pt = qt(Wr)
say(f" |W orthogonal| {n(Wr@Wr.T - np.eye(2*dimc)):.1e}; turning rank {int(round(np.trace(Pt)))} of {2*dimc}")
say(f" A'^2 + 1: {n(Ap@Ap + np.eye(2*dimc)):.1e};  [A', W]: {n(Ap@Wr - Wr@Ap):.1e};  {{A', I_c}}: {n(Ap@Ic + Ic@Ap):.1e};  [A', J_time]: {n(Ap@Jt - Jt@Ap):.1e}")
say(f" [I_c, J_time]: {n(Ic@Jt - Jt@Ic):.1e};  S = I_c J_time: |S^2 - P| {n((Ic@Jt)@(Ic@Jt) - Pt):.1e}; |S - S^T| {n(Ic@Jt - (Ic@Jt).T):.1e}")
say("  so for I_c: {I_c, A', I_c A'} is a quaternion algebra commuting with the step (quaternionic in Peres' sense);"
    " for J_time: A' and I_c are J-linear symmetries (charge conjugation and the charge's U(1)), not phases.")
# no operator commuting with the step anticommutes with J_time (proof by hand); numerical: the commutant of W intersected with the J-anticommutant
# (spot check with random elements of the commutant built as polynomials in W, W^T and the known symmetries)

# ---------- (iii) the chi's phase (right turns) on the light band of a cube axis
say("\n=== (iii) the chi's phase (right turns R_a) against J_time on the light band of a cube axis ===")
sys.path.insert(0, '<local-path>')
from partA3 import VL, band, TW
k = np.array([1.0, 0, 0]); JLt, _ = qt(VL(k)); E = band(VL(k), 0.5); j = E.T@JLt@E
for nm, M in [('D(Rx,Rx)', TW.D2(TW.Rx, TW.Rx)), ('D(Ry,Ry)', TW.D2(TW.Ry, TW.Ry)), ('D(Rz,Rz)', TW.D2(TW.Rz, TW.Rz)), ('S8', np.ones((8, 8))/4 - np.eye(8)), ('Rev', TW.Rev)]:
    Mc = E.T@M@E
    say(f"  {nm}: |M - J| {n(Mc - j):.2f}, |M + J| {n(Mc + j):.2f}; <M,J>/4 = {np.trace(Mc.T@j)/4:+.3f}; |M^2+1| {n(Mc@Mc + np.eye(4)):.1e}; [M, V] on E: {n(Mc@(E.T@VL(k)@E) - (E.T@VL(k)@E)@Mc):.1e}")
# Pauli matrices for the time i: sigma_a = -J D(Ra,Ra) on E (hermitian, square 1, J-linear)
sg = [-j@(E.T@TW.D2(R, R)@E) for R in (TW.Rx, TW.Ry, TW.Rz)]
say("  sigma_a = -J D(Ra,Ra)|_E: symmetric", [round(n(s - s.T), 12) for s in sg], " square 1", [round(n(s@s - np.eye(4)), 12) for s in sg],
    " pairwise anticommute", [round(n(sg[a]@sg[b] + sg[b]@sg[a]), 12) for a, b in [(0, 1), (0, 2), (1, 2)]],
    " sigma_x sigma_y = J sigma_z ?", round(n(sg[0]@sg[1] - j@sg[2]), 12), "or -J sigma_z:", round(n(sg[0]@sg[1] + j@sg[2]), 12))
open('<local-path>', 'w').write("\n".join(lines) + "\n")
