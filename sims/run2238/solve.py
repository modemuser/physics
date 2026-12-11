"""Run 2238: re-solve run 2230's atom (CRY-2071) per parity sector and keep the vectors here.
Usage: solve.py aB L par k     -> vec/a<aB>_L<L>_<par>.npz (levels, vectors in weighted coordinates, octant sites, weights)
"""
import sys, os, math, time, json, resource
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run2230"))
from atomlib import Sector
HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "vec"), exist_ok=True)

aB = float(sys.argv[1]); L = int(sys.argv[2]); par = sys.argv[3]; k = int(sys.argv[4])
m = math.pi / 4; M = math.tan(m); g = math.pi / (M * aB); E1c = -1 / (2 * M * aB ** 2)
t0 = time.time()
S = Sector(L, g, m, par, keep_lam=False)
op = LinearOperator((S.n, S.n), matvec=S.H, dtype=float)
ev, vec = eigsh(op, k=k, which='SA', tol=1e-10, ncv=max(2 * k + 6, 16), maxiter=200000,
                v0=np.random.default_rng(1).normal(size=S.n))
o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
res = [float(np.linalg.norm(S.H(vec[:, i]) - ev[i] * vec[:, i])) for i in range(k)]
np.savez(os.path.join(HERE, "vec", f"a{aB:g}_L{L}_{par}.npz"), E=ev, vec=vec, x=S.x, y=S.y, z=S.z, w=S.w,
         aB=aB, L=L, par=par, resid=res)
rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9
print(f"a_B={aB:g} L={L} {par} n={S.n} t={time.time()-t0:.0f}s maxRSS={rss:.2f}GB", flush=True)
for i in range(k):
    print(f"   E/E1c={ev[i]/E1c:.6f}  <r>/a_B={np.sum(vec[:,i]**2*S.r)/aB:.3f}  resid={res[i]:.1e}", flush=True)
