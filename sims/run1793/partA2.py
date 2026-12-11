"""Run 1793 part A2: the quarter turn of time on the walk V* (left hand) and V_R (right hand), fibre by fibre;
against the Bell instance's J_L = Rev D2(Lx,Lx), J_R = Rev D2(Rx,Rx), Z = D2(1,-1), and the tower's pair.
Also: the joint step's quarter turn on the pair (one time) against each walker's own (two times)."""
import sys, json
import numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import lib96 as L96
import tower as TW
lines = []; out = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); lines.append(s)
def real(M):
    M = np.asarray(M)
    if np.iscomplexobj(M): assert np.abs(M.imag).max() < 1e-12; M = M.real
    return M.copy()
def VL(k): return real(L96.Vst(k))
def VR(k): return real(L96.VR(k))
def qt(V, tol=1e-6):
    A = (V - V.T)/2; w, U = np.linalg.eigh(-A@A); s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    return A@((U[:, keep]*(1/s[keep]))@U[:, keep].T), U[:, keep]@U[:, keep].T
n = lambda M: float(np.abs(M).max())
JL, JR, Z, e0 = TW.JL, TW.JR, TW.Zfb, TW.e0
# sanity: the libs' turns are the tower's
say("lib96 L == tower L:", all(np.allclose(L96.L[a], M) for a, M in enumerate([TW.Lx, TW.Ly, TW.Lz])) if hasattr(L96, 'L') else 'n/a')

say("\n=== 1. the left walker on a cube axis, k = (kx,0,0) ===")
for kx in (0.3, 1.0, 2.0, 2.9):
    k = np.array([kx, 0, 0]); V = VL(k); J, P = qt(V)
    ph = np.sort(np.angle(np.linalg.eigvals(V)))
    say(f" |k| = {kx}: eigenphases {np.round(ph, 4)}; moving rank {int(round(np.trace(P)))}")
    say(f"   |J - P J_L P| = {n(J - P@JL@P):.1e}; |J - J_L| = {n(J - JL):.2e}; |(1-P) e0| = {np.linalg.norm((np.eye(8)-P)@e0):.3f};"
        f" |(1-P) J_L e0| = {np.linalg.norm((np.eye(8)-P)@JL@e0):.3f}")
    say(f"   Z J + J Z = {n(Z@J + J@Z):.1e} (Z antilinear for the time i);  Z J - J Z = {n(Z@J - J@Z):.2f}")
    # positive-frequency eigenspaces and their multiplicity
    w, U = np.linalg.eig(V); pos = np.angle(w)
    vals, cnt = np.unique(np.round(pos[(pos > 1e-9) & (pos < np.pi - 1e-9)], 8), return_counts=True)
    say(f"   positive frequencies and complex multiplicities: {dict(zip(vals.tolist(), cnt.tolist()))}")
out['axis'] = 'see A2.out'

say("\n=== 2. the left walker at generic k ===")
rng = np.random.default_rng(93)
for _ in range(3):
    k = rng.uniform(-2.5, 2.5, 3); V = VL(k); J, P = qt(V)
    say(f" k = {np.round(k,3)}: |J - P J_L P| = {n(J - P@JL@P):.2f}; |ZJ + JZ| = {n(Z@J + J@Z):.2f}; |ZJ - JZ| = {n(Z@J - J@Z):.2f}")

say("\n=== 3. the right walker on the axis: J(V_R) against J_R ===")
for kx in (0.3, 1.0, 2.0):
    k = np.array([kx, 0, 0]); V = VR(k); J, P = qt(V)
    say(f" |k| = {kx}: |J(V_R) - P J_R P| = {n(J - P@JR@P):.1e}; |J(V_R) + P J_R P| = {n(J + P@JR@P):.1e}; |(1-P)e0| = {np.linalg.norm((np.eye(8)-P)@e0):.3f}")

say("\n=== 4. the tower's pair psi = (e0 e0 + J_L e0 J_R e0)/sqrt2 against the two walkers' time quarter turns ===")
psi = (np.outer(e0, e0) + np.outer(JL@e0, JR@e0))/np.sqrt(2)        # coefficient matrix psi[i,j]
kx = 1.0; k = np.array([kx, 0, 0])
J1, P1 = qt(VL(k)); J2, P2 = qt(VR(k))
A1 = lambda M: M@psi; A2 = lambda M: psi@M.T                       # (M x 1) psi, (1 x M) psi
say(f" (J1 x 1 - 1 x J2) psi = {n(A1(J1) - A2(J2)):.2e};  (J1 x 1 + 1 x J2) psi = {n(A1(J1) + A2(J2)):.2e}")
say(f" (J_L x 1 + 1 x J_R) psi = {n(A1(JL) + A2(JR)):.1e}  (run 1790's relation)")
# the joint step's quarter turn on the pair, one time: V1 x V2
Vp = np.kron(VL(k), VR(k)); Jp, Pp = qt(Vp)
v = psi.reshape(-1)
say(f" joint step V1 x V2: |(1 - P_pair) psi| = {np.linalg.norm((np.eye(64)-Pp)@v):.3f}  (part of psi where the pair's phase does not turn)")
say(f"   |J_pair psi - (J1 x 1) psi| = {np.linalg.norm(Jp@v - A1(J1).reshape(-1)):.3f};  |J_pair psi + (J1 x 1) psi| = {np.linalg.norm(Jp@v + A1(J1).reshape(-1)):.3f}")
# frequencies of the pair state: decompose psi on joint eigenvectors
w1, U1 = np.linalg.eig(VL(k)); w2, U2 = np.linalg.eig(VR(k))
C = np.linalg.solve(U1, np.linalg.solve(U2, psi.T.astype(complex)).T)   # psi = U1 C U2^T
wts = {}
for a in range(8):
    for b in range(8):
        if abs(C[a, b]) > 1e-9:
            key = (round(float(np.angle(w1[a])), 4), round(float(np.angle(w2[b])), 4))
            wts[key] = wts.get(key, 0) + abs(C[a, b])**2
tot = sum(wts.values())
say(" the pair's weight on (frequency of walker L, frequency of walker R) [eigenphase of the step; angle(e^{-i w}) convention of numpy]:")
for kk, vv in sorted(wts.items()): say(f"    {kk}: {vv/tot:.4f}")

say("\n=== 5. the central i of run 1741 / 1790 in time terms: I_c J_time = S, the sign of frequency ===")
# complexified fibre: J acts complex-linearly; its eigenvalues are +-i; S = i J has eigenvalues -+1
J, P = qt(VL(k)); Sg = 1j*J
w, U = np.linalg.eig(VL(k))
for a in range(8):
    u = U[:, a]; s_ = np.vdot(u, Sg@u)/np.vdot(u, u)
    say(f"    eigenphase {np.angle(w[a]):+.4f}: <i J> = {s_.real:+.3f}")
json.dump(out, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(lines) + "\n")
