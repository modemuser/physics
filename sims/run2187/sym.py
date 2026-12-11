"""run2187: symmetries of run 1803's 16-component step: unitary D_R with D U(q) D^-1 = U(R q) for the 48 signed
permutations R; antiunitary T with T U(q) T^-1 = U(-R q)^dagger; and the w/theta band labels."""
import sys, os, math, itertools
sys.dont_write_bytecode = True
import numpy as np
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/run1803"); cwd = os.getcwd(); os.chdir(ROOT + "/sims/run1803"); import lib03; os.chdir(cwd)
m = math.pi / 4
rng = np.random.default_rng(0); qs = rng.uniform(-1.3, 1.3, (8, 3))
I = np.eye(16)
def nullD(U1, U2, conj=False):
    A = np.concatenate([np.kron(I, b) - np.kron(a.T, I) for a, b in zip(U1, U2)])
    s = np.linalg.svd(A, compute_uv=False)
    return int((s < 1e-9).sum()), s[-3:]
Rs = []
for p in itertools.permutations(range(3)):
    for sg in itertools.product([1, -1], repeat=3):
        R = np.zeros((3, 3)); 
        for i in range(3): R[i, p[i]] = sg[i]
        Rs.append(R)
U = lib03.U_b(qs, m)
print("unitary symmetries D U(q) D^-1 = U(Rq):")
cnt = 0
for R in Rs:
    U2 = lib03.U_b(qs @ R.T, m)
    n, s = nullD(U, U2)
    if n: cnt += 1
    print(f" det {np.linalg.det(R):+.0f} R={R.astype(int).tolist()} null={n}")
print("count", cnt)
# antiunitary: D U(q)^* D^-1 = U(Rq)^dagger  (time reversal with q -> -q included via R = -1 etc.)
print("antiunitary D U(q)* D^-1 = U(R q)^dagger:")
for R in Rs:
    U2 = np.conj(np.swapaxes(lib03.U_b(qs @ R.T, m), 1, 2))
    n, s = nullD(np.conj(U), U2)
    if n: print(f" det {np.linalg.det(R):+.0f} R={R.astype(int).tolist()} null={n}")
