"""run2187: the 16 symmetries found by sym.py: D_R matrices, the group they form (double group?), time reversal T^2,
and how they act on the w / theta doublets at rest."""
import sys, os, math, itertools
sys.dont_write_bytecode = True
import numpy as np
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/run1803"); cwd = os.getcwd(); os.chdir(ROOT + "/sims/run1803"); import lib03; os.chdir(cwd)
m = math.pi / 4
rng = np.random.default_rng(0); qs = rng.uniform(-1.3, 1.3, (8, 3))
I = np.eye(16)
def solveD(U1, U2):
    A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(U1, U2)])
    u, s, vh = np.linalg.svd(A)
    D = vh[-1].conj().reshape(16, 16, order="F")
    D = D / np.sqrt(abs(np.trace(D.conj().T @ D)) / 16)
    return D, s[-1], s[-2]
U = lib03.U_b(qs, m)
def Rmat(perm, sg):
    R = np.zeros((3, 3))
    for i in range(3): R[i, perm[i]] = sg[i]
    return R
gens = {"C2x": Rmat((0,1,2),(1,-1,-1)), "C4y": Rmat((2,1,0),(1,1,-1)), "P": -np.eye(3)}
Ds = {}
for k, R in gens.items():
    D, s1, s2 = solveD(U, lib03.U_b(qs @ R.T, m)); Ds[k] = D
    print(k, "R=", R.astype(int).tolist(), "resid", s1, "next", s2, "unitary", abs(D.conj().T @ D - I).max())
    for n in (2, 4):
        Dn = np.linalg.matrix_power(D, n); ph = Dn[np.unravel_index(abs(Dn).argmax(), Dn.shape)]
        print(f"   D^{n} = c * 1 ? dev {abs(Dn - Dn.trace()/16*I).max():.2e}  c={Dn.trace()/16:.4f}")
# fix phases: C4y^4 = c -> rescale D so that C4y^4 = -1 (double group) if possible
# time reversal: T = D K with D U(q)^* D^-1 = U(-q)^dagger
A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(np.conj(U), np.conj(np.swapaxes(lib03.U_b(-qs, m), 1, 2)))])
u, s, vh = np.linalg.svd(A); DT = vh[-1].conj().reshape(16, 16, order="F"); DT = DT / np.sqrt(abs(np.trace(DT.conj().T @ DT)) / 16)
print("T resid", s[-1], s[-2], "T^2 = D D^* =", np.round((DT @ DT.conj()).trace() / 16, 6), "dev", abs(DT @ DT.conj() - (DT @ DT.conj()).trace()/16*I).max())
np.savez("symD.npz", C2x=Ds["C2x"], C4y=Ds["C4y"], P=Ds["P"], T=DT)
# spin generators JT: do D's rotate them like vectors?
J = [np.array(j) for j in lib03.JT]
for k in ("C2x", "C4y"):
    D = Ds[k]; R = gens[k]
    rot = [D @ J[a] @ D.conj().T for a in range(3)]
    want = [sum(R[a, b] * J[b] for b in range(3)) for a in range(3)]   # J_a -> R_ab J_b ?
    print(k, "D J D^-1 = R J ?", max(abs(rot[a] - want[a]).max() for a in range(3)),
          " = R^T J ?", max(abs(rot[a] - sum(R[b, a] * J[b] for b in range(3))).max() for a in range(3)))
print("J commute with U(0)?", max(abs(J[a] @ lib03.U_b(np.zeros((1,3)), m)[0] - lib03.U_b(np.zeros((1,3)), m)[0] @ J[a]).max() for a in range(3)))
print("JT casimir eigenvalues", np.round(np.linalg.eigvalsh(sum(j @ j for j in J).real if np.allclose(sum(j@j for j in J).imag,0) else sum(j@j for j in J)),4))
