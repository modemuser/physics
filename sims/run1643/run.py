"""run1643 part 1 driver: falls of packets, walk vs ensemble. Writes results_walk.json"""
import sys, json, time, os
os.environ['OMP_NUM_THREADS'] = '2'
sys.path.insert(0, '<local-path>')
import numpy as np
from multiprocessing import Pool
import walk
from walk import *
T = 40
SIG = {0.1: 8.0, 0.2: 6.0, 0.3: 6.0, 0.5: 4.0, 0.8: 4.0}

def free_case(nu_sig):
    nu, sig, n1c = nu_sig
    f = run_walk(nu, 0.0, n1c, sig, T, free=True)
    return (nu, sig, n1c), f

def case(args):
    nu, M, n1c = args
    sig = SIG[nu]
    t0 = time.time()
    w = run_walk(nu, M, n1c, sig, T)
    return args, w, time.time() - t0

def profile_ens(e, xc, ph):
    xp = (e['xf'] - xc) @ ph
    hist, _ = np.histogram(xp, bins=np.arange(-30, 30.01, 0.5))
    return hist / len(xp)

if __name__ == '__main__':
    cases = []
    for nu in (0.2, 0.3, 0.5, 0.8):
        for M in (0.1, 0.3, 0.6):
            for n1c in (20, 28, 36):
                cases.append((nu, M, n1c))
    for M in (0.1, 0.3, 0.6): cases.append((0.1, M, 36))
    frees = sorted({(nu, SIG[nu], n1c) for nu, M, n1c in cases})
    t0 = time.time()
    with Pool(4) as pool:
        fr = dict(pool.map(free_case, frees))
        res = pool.map(case, cases)
    print('walks done', time.time() - t0, flush=True)
    out = []
    for (nu, M, n1c), w, secs in res:
        sig = SIG[nu]; d = n1c * np.sqrt(3) / 2
        f = fr[(nu, sig, n1c)]
        ph = w['pos_hat']
        xw = (w['x'] - f['x']) @ ph
        kw = (w['k'] - f['k']) @ ph
        e = run_ens(nu, M, n1c, sig, T, n=100000); ef = run_ens(nu, M, n1c, sig, T, n=100000, free=True)
        xe = (e['x'] - ef['x']) @ ph
        ke = (e['k'] - ef['k']) @ ph
        # profile (L1 distance /2 between walk and ensemble marginal densities, bins of 0.5 cube, along s1 hat)
        he = profile_ens(e, w['xc'], ph); hw = w['hist']
        # smooth both over 4 bins (2 cubes) to remove lattice sampling
        ker = np.ones(4) / 4
        sm = lambda h: np.convolve(h, ker, mode='same')
        l1 = 0.5 * np.abs(sm(hw) - sm(he)).sum() / sm(he).sum()
        aN = M / (4 * d * d)
        Nd = (2 - M / d) / (2 + M / d)
        apt = nu * (M / d ** 2) * (4 / (2 + M / d) ** 2) / (4 * np.tan(nu * Nd))      # point particle at rest, exact Hamiltonian (P1 with exact N')
        out.append(dict(nu=nu, M=M, d=d, n1c=n1c, sigma=sig,
                        a_walk_T40=-2 * xw[-1] / T ** 2 / aN, a_ens_T40=-2 * xe[-1] / T ** 2 / aN,
                        a_walk_T20=-2 * xw[len(xw) // 2] / 20 ** 2 / aN, a_ens_T20=-2 * xe[len(xe) // 2 * 2 - 0 if False else 40] / 20 ** 2 / aN,
                        a_fit_walk=-fit_a(w['t'], xw, T) / aN, a_fit_ens=-fit_a(e['t'], xe, T) / aN,
                        ratio_x_T40=xw[-1] / xe[-1], ratio_x_T20=xw[len(xw) // 2] / xe[40],
                        a_point_over_Newton=apt / aN, nu_cot_nu=nu / np.tan(nu),
                        k_walk_T40=kw[-1], k_ens_T40=ke[-1],
                        l1_profile=float(l1), edge=float(w['edge'].max()), norm=w['norm'],
                        perp=float(np.linalg.norm((w['x'][-1] - f['x'][-1]) - ((w['x'][-1] - f['x'][-1]) @ ph) * ph)), secs=secs))
        print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in out[-1].items()}, flush=True)
    json.dump(out, open(OD + 'results_walk.json', 'w'), indent=1)
