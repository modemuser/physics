"""Run 1793 part A3: a complex qubit for the TIME quarter turn: the twofold light band on a cube axis.
(a) E = the real 4-dim eigenspace of V*(k), k = (kx,0,0), at the light frequency |k|/2; J_time restricted to E: C^2.
(b) which of the tower's label-wise operators, compressed to E, are J-linear; the J-linear algebra they generate.
(c) the tower's pair projected to E_L (x) E_R: identified or anti-identified for (J_L-time, J_R-time); its complex Schmidt
    coefficients with walker R read through the transported i -J(V_R) = J(V_R^-1) = T1 J(V*) T1^-1 (RightHandIsBackward).
(d) Renou's functional (run 1790's code) on that complex pair with complex (J-linear) Pauli settings."""
import sys, json, itertools
import numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import lib96 as L96
import tower as TW
import renou as RN
lines = []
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
def band(V, om, tol=1e-7):
    """real orthonormal basis of the invariant subspace for eigenvalues e^{+-i om}"""
    C = (V + V.T)/2; w, U = np.linalg.eigh(C); return U[:, np.abs(w - np.cos(om)) < tol]
n = lambda M: float(np.abs(M).max())
kx = 1.0; k = np.array([kx, 0, 0])
T1 = real(L96.T1)
say("check RightHandIsBackward: |T1 V* T1^T - V_R^T| =", f"{n(T1@VL(k)@T1.T - VR(k).T):.1e}",
    "; |J(V_R) + T1 J(V*) T1^T| =", f"{n(qt(VR(k))[0] + T1@qt(VL(k))[0]@T1.T):.1e}")

JLt, _ = qt(VL(k)); JRt, _ = qt(VR(k))
EL = band(VL(k), kx/2); ER = band(VR(k), kx/2)
say(f"light band at |k|/2 = {kx/2}: real dims E_L {EL.shape[1]}, E_R {ER.shape[1]}")
jL = EL.T@JLt@EL; jR = ER.T@JRt@ER
say(f"  J restricted: |jL^2+1| {n(jL@jL+np.eye(4)):.1e}, |jR^2+1| {n(jR@jR+np.eye(4)):.1e}")

# (b) tower operators compressed to E_L
Lx, Ly, Lz, Rx, Ry, Rz = TW.Lx, TW.Ly, TW.Lz, TW.Rx, TW.Ry, TW.Rz
D2 = TW.D2; Rev = TW.Rev; Z = TW.Zfb; I4 = np.eye(4)
cands = {'Rev': Rev, 'Z': Z, 'J_L Z': TW.JL@Z, 'Rev Z': Rev@Z,
         'D(Lx,Lx)': D2(Lx, Lx), 'D(Ly,Ly)': D2(Ly, Ly), 'D(Lz,Lz)': D2(Lz, Lz),
         'D(Rx,Rx)': D2(Rx, Rx), 'D(Ry,Ry)': D2(Ry, Ry), 'D(Rz,Rz)': D2(Rz, Rz),
         'D(Lx,-Lx)': D2(Lx, -Lx), 'D(Ly,-Ly)': D2(Ly, -Ly), 'D(Lz,-Lz)': D2(Lz, -Lz),
         'Rev D(Ly,Ly)': Rev@D2(Ly, Ly), 'Rev D(Lz,Lz)': Rev@D2(Lz, Lz), 'Rev D(Ry,Ry)': Rev@D2(Ry, Ry), 'Rev D(Rz,Rz)': Rev@D2(Rz, Rz),
         'S8': TW.D2(I4, I4)*0 + (np.ones((8, 8))/4 - np.eye(8))}
say("\n(b) compressions to E_L (P_E M P_E): keeps E? J-linear part, antilinear part")
lin_ops = []
for nm, M in cands.items():
    Mc = EL.T@M@EL
    leak = np.linalg.norm((np.eye(8) - EL@EL.T)@M@EL)
    linp = (Mc - jL@Mc@jL)/2; antp = (Mc + jL@Mc@jL)/2
    say(f"  {nm:14s}: leaves E {leak:.2f}; |J-linear part| {np.linalg.norm(linp):.2f}; |antilinear part| {np.linalg.norm(antp):.2f}")
    if leak < 1e-9 and np.linalg.norm(antp) < 1e-9 and np.linalg.norm(linp) > 1e-9: lin_ops.append((nm, Mc))
say("  exactly J-linear and keeping E:", [nm for nm, _ in lin_ops])
alg = TW.algebra([M for _, M in lin_ops] + [jL], 4)
say(f"  real algebra generated with J on E_L: dimension {len(alg)} (M_2(C) is 8; C is 2)")
# J-linear parts of the analysers that do NOT keep E: compress and take the J-linear part, then the generated algebra
linparts = []
for nm in ('Z', 'J_L Z', 'Rev', 'D(Rx,Rx)', 'D(Ry,Ry)', 'D(Rz,Rz)', 'Rev D(Ry,Ry)', 'Rev D(Rz,Rz)'):
    Mc = EL.T@cands[nm]@EL; lp = (Mc - jL@Mc@jL)/2
    if np.linalg.norm(lp) > 1e-9: linparts.append(lp)
alg2 = TW.algebra(linparts + [jL], 4)
say(f"  with the J-linear parts of compressed Z, JZ, Rev, D(R,R), Rev D(R,R): algebra dimension {len(alg2)}")

# (c) the tower pair on E_L (x) E_R
e0 = TW.e0; psi = (np.outer(e0, e0) + np.outer(TW.JL@e0, TW.JR@e0))/np.sqrt(2)
c = EL.T@psi@ER       # 4x4 real coefficients on E_L x E_R
wE = np.sum(c**2)
say(f"\n(c) weight of the tower pair on E_L x E_R: {wE:.4f}")
idf = jL@c - c@jR.T; anti = jL@c + c@jR.T
say(f"  (jL x 1 - 1 x jR) c = {np.linalg.norm(idf):.2e}  (identified);  (jL x 1 + 1 x jR) c = {np.linalg.norm(anti):.2e}  (anti-identified)")
# complex form: walker L with i = jL, walker R with i = -jR (the transported i). complex basis: vectors b with jL b = ... choose b1, b2 orthonormal, J-complex basis {b1, b2}, real basis {b1, J b1, b2, J b2}
def cbasis(j):
    v1 = np.eye(4)[:, 0]; v1 = v1/np.linalg.norm(v1); u1 = j@v1
    rest = np.eye(4) - np.outer(v1, v1) - np.outer(u1, u1); w, U = np.linalg.eigh(rest); v2 = U[:, -1]; u2 = j@v2
    return np.c_[v1, u1, v2, u2]
def to_complex(cmat, jA, jB):
    """real coefficient matrix c on A x B, complex structures jA, jB, identified sector -> complex 2x2 matrix"""
    BA = cbasis(jA); BB = cbasis(jB)
    cc = BA.T@cmat@BB      # in real bases (v1,u1,v2,u2)
    # x = sum over complex coefficients: real tensor  v_a(x)v_b -> ... use the map: complex tensor product C^2 (x)_C C^2 inside identified sector:
    # z_{ab} for z = x + i y corresponds to x (v_a v_b - u_a u_b) + y (u_a v_b + v_a u_b), each pure term norm sqrt2
    Z_ = np.zeros((2, 2), complex)
    for a in range(2):
        for b in range(2):
            vv = cc[2*a, 2*b]; uu = cc[2*a+1, 2*b+1]; uv = cc[2*a+1, 2*b]; vu = cc[2*a, 2*b+1]
            Z_[a, b] = ((vv - uu) + 1j*(uv + vu))/np.sqrt(2)
    return Z_
Zc = to_complex(c, jL, -jR)
sv = np.linalg.svd(Zc, compute_uv=False)
say(f"  complex 2x2 coefficients (walker R read with the transported i -J(V_R)): Schmidt values {np.round(sv, 6)}; ratio {sv[1]/sv[0]:.6f}")
say(f"  norm check: |Zc|^2 = {np.sum(np.abs(Zc)**2):.6f} vs weight {wE:.6f}")
# (d) the functional with two copies of this normalised complex pair, complex Pauli settings adapted by the Schmidt bases
if sv[1] > 1e-9:
    U, s, Vh = np.linalg.svd(Zc/np.linalg.norm(Zc))
    # Zc = U diag(s) Vh ; maximally entangled iff s equal. Local unitaries map it to diag(s): Phi+-like
    sig = [np.array([[1, 0], [0, -1]], complex), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]])]
    # state in standard form phi = diag(s) (coefficient matrix), A and C observables as run 1790 (Z, X, Y)
    phi = np.diag(s).astype(complex)
    PA = sig; Cobs = []
    for (p, q) in RN.PAIRS: Cobs += [(sig[p] + sig[q])/np.sqrt(2), (sig[p] - sig[q])/np.sqrt(2)]
    PiB = []
    Phi = np.eye(2)/np.sqrt(2)
    X2, Z2 = sig[1], sig[0]
    for (b1, b2) in RN.BS:
        v = (np.kron(np.linalg.matrix_power(X2, b1)@np.linalg.matrix_power(Z2, b2), np.eye(2))@Phi.reshape(4)).astype(complex)
        PiB.append(np.outer(v, v.conj()))
    T = RN.Tval(phi, phi, PA, Cobs, PiB)
    say(f"  Renou's functional, two copies of this pair, complex Z, X, Y (J-linear): T = {T:.12f}; 6 sqrt2 = {6*np.sqrt(2):.12f}")
open('<local-path>', 'w').write("\n".join(lines) + "\n")
