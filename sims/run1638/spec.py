"""run1638 item 2/3: spectrum of the marked walk at wavevector k along x; statics at complex k."""
import sys, json, time; sys.path.insert(0,'<local-path>')
from lib import *
import scipy.sparse.linalg as spl
from multiprocessing import Pool
def top(k, gam, Lq, nev=14):
    op = Op(np.asarray(k, complex), gam, Lq); n = op.Nq * 64
    L = spl.LinearOperator((n, n), matvec=op.matvec, dtype=complex)
    ev = spl.eigs(L, k=nev, which='LM', return_eigenvectors=False, ncv=min(n-1, 60), tol=1e-10, maxiter=5000)
    return sorted(ev, key=lambda z: -abs(z))
def job(args):
    tag, k, gam, Lq = args
    t = time.time()
    ev = top(k, gam, Lq)
    return dict(tag=tag, k=[complex(x) for x in k], gamma=gam, Lq=Lq, ev=[(z.real, z.imag) for z in ev], sec=time.time() - t)
def harm_k(a):
    ky = 2 * np.arccos(1 / np.cosh(a / 2)); return np.array([1j * a, ky, 0])
if __name__ == '__main__':
    jobs = []
    for gam in (1.0, 0.5, 0.3, 0.1):
        for kx in (0.05, 0.1, 0.2, 0.4, 0.7, 1.0, 1.5):
            jobs.append(('small', [kx, 0, 0], gam, 16))
    for Lq in (10, 12, 24):
        for gam in (0.3, 0.1):
            jobs.append(('conv', [0.2, 0, 0], gam, Lq))
    for gam in (1.0, 0.5, 0.3, 0.1):
        for a in (0.2, 0.4, 0.8):
            jobs.append(('static', list(harm_k(a)), gam, 16))
    res = []
    with Pool(8) as p:
        for r in p.imap_unordered(job, jobs):
            res.append(r); print(r['tag'], r['gamma'], r['Lq'], r['k'][0], round(r['sec']), flush=True)
            json.dump(res, open('<local-path>', 'w'), indent=1, default=str)
    json.dump(res, open('<local-path>', 'w'), indent=1, default=str)
    print('done')
