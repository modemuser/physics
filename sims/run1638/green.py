"""run1638 item 4: density response n_k(t) of the marked walk to an incoherent unit injection (place-diagonal, links uniform, I/8) at the origin at t=0,
for k along x; 3D radial reconstruction (isotropic average, k along x) of a point sink; T ticks exact, tail by the slowest mode lam0(k) fitted from the last steps."""
import sys, json, time; sys.path.insert(0,'<local-path>')
from lib import *
from multiprocessing import Pool
T = int(sys.argv[3]) if len(sys.argv) > 3 else 200
def one(args):
    kx, gam, Lq = args
    op = Op(np.array([kx, 0, 0], complex), gam, Lq)
    R = np.broadcast_to(np.eye(8) / 8, (op.Nq, 8, 8)).astype(complex).copy()
    n = [1.0 + 0j]
    for t in range(T):
        R, Z = op.step(R); n.append(np.trace(Z))
    n = np.array(n)
    return kx, n
if __name__ == '__main__':
    gam = float(sys.argv[1]); Lq = int(sys.argv[2])
    ks = np.concatenate([np.arange(0.02, 0.5, 0.02), np.arange(0.5, 1.2, 0.05), np.arange(1.2, 3.01, 0.1)])
    t0 = time.time()
    with Pool(6) as p: out = p.map(one, [(k, gam, Lq) for k in ks], chunksize=1)
    ks = np.array([o[0] for o in out]); N = np.array([o[1] for o in out])
    np.savez(f'<local-path>', k=ks, n=N, T=T)
    print('done', gam, Lq, time.time() - t0, 'imag max', abs(N.imag).max())
