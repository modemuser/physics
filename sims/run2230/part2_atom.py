"""Run 2230, part 2: the atom of CRY-1569 built by the machine, solved per parity sector of the three mirrors.

H = [omega(k) - m] - g K on the body-centred net, cos omega = cos m cx cy cz, m = pi/4 (M = tan m = 1),
g = pi/(M a_B) (the coupling: put in), K the net's own kernel (-Delta_net)^-1 delta (atomlib.kinf_table).
Continuum hydrogen with these: V -> -(g/pi)/r = -alpha/r, alpha = g/pi = 1/(M a_B); E_n = -M alpha^2/(2 n^2) = -1/(2 M a_B^2 n^2).

Usage: part2_atom.py aB L par k [save]
   par in eee (s, d_Eg), eeo (p_z, f), ooe (d_xy), ooo (f_xyz);  k = number of lowest levels.
Writes res/<aB>_<L>_<par>.json (levels in units of the continuum E_1, mean radii) and, with 'save', the vectors.
"""
import sys, os, json, math, time
sys.dont_write_bytecode = True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atomlib import Sector

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "res"), exist_ok=True)

def solve(aB, L, par, k, save=False, tol=1e-10):
    m = math.pi / 4; M = math.tan(m); g = math.pi / (M * aB)
    E1c = -1 / (2 * M * aB ** 2)
    t0 = time.time()
    S = Sector(L, g, m, par, keep_lam=False)
    nmv = [0]
    def mv(v):
        nmv[0] += 1
        return S.H(v)
    op = LinearOperator((S.n, S.n), matvec=mv, dtype=float)
    rng = np.random.default_rng(1)
    ncv = max(2 * k + 6, 16)
    ev, vec = eigsh(op, k=k, which='SA', tol=tol, ncv=ncv, maxiter=200000, v0=rng.normal(size=S.n))
    o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
    lev = []
    for i in range(k):
        v = vec[:, i]
        res = np.linalg.norm(S.H(v) - ev[i] * v)
        lev.append(dict(E=float(ev[i]), ratio=float(ev[i] / E1c), r=float(np.sum(v * v * S.r)),
                        r2=float(np.sum(v * v * S.r ** 2)), resid=float(res),
                        edge=float(np.sum((v * v)[S.r > 0.8 * L / 2]))))
    out = dict(aB=aB, L=L, par=par, k=k, n=S.n, g=g, E1c=E1c, nmv=nmv[0], time=time.time() - t0, levels=lev)
    fn = os.path.join(HERE, "res", f"a{aB:g}_L{L}_{par}.json")
    json.dump(out, open(fn, "w"), indent=1)
    if save:
        np.savez(os.path.join(HERE, "res", f"vec_a{aB:g}_L{L}_{par}.npz"), vec=vec[:, :min(k, 4)].astype(np.float64),
                 x=S.x, y=S.y, z=S.z)
    return out

if __name__ == "__main__":
    aB = float(sys.argv[1]); L = int(sys.argv[2]); par = sys.argv[3]; k = int(sys.argv[4])
    save = len(sys.argv) > 5 and sys.argv[5] == "save"
    o = solve(aB, L, par, k, save)
    print(f"a_B={aB:g} L={L} {par} n={o['n']} matvecs={o['nmv']} t={o['time']:.1f}s")
    for l in o["levels"]:
        print(f"   E={l['E']:+.8f}  E/E1c={l['ratio']:.6f}  <r>/a_B={l['r']/aB:.3f}  edge={l['edge']:.1e}  resid={l['resid']:.1e}")
    sys.stdout.flush()
