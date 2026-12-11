"""Run 1283, second script: dispersion of the face modes, the other in-plane points, other angle profiles, widening.
Reads the points from results.json (scan of run.py)."""
import json, sys, time
import numpy as np
sys.path.insert(0, '<local-path>')
sys.argv = sys.argv[:1]
from lib import *
exec(open('<local-path>').read())
pi = np.pi; t0 = time.time()
R = json.load(open('<local-path>'))
OUT = {}

TH = 0.4
N, lo, hi = 120, 40, 80
a = angle_profile(N, 'slab', TH, lo, hi)
POINTS = [(0.0, 0.0), (pi/2, pi/2), (pi/2, -pi/2)]

# C2. the scan again, with the clusters at +-pi kept whole; counts of bound modes per face
def scan(th=0.4, N=120, lo=40, hi=80, M=16):
    a_ = angle_profile(N, 'slab', th, lo, hi)
    ks = -pi/2 + (pi/M)*np.arange(M + 1)
    rows = []
    for kx in ks:
        for ky in ks:
            modes, E, V, Ch, Us, res = modes_at(kx, ky, a_, [lo, hi])
            rows.append(dict(kx=round(float(kx/pi), 5), ky=round(float(ky/pi), 5),
                faces=[sorted([round(m['E'], 6) for m in modes if m['face'] == f]) for f in (0, 1)],
                min_abs_E_all=round(float(np.min(np.abs(E))), 5)))
    return rows
OUT['C2_scan'] = scan()
import collections
OUT['C2_counts_per_face_pairs'] = {str(k): v for k, v in collections.Counter((len(r_['faces'][0]), len(r_['faces'][1])) for r_ in OUT['C2_scan']).items()}
print('C2', time.time() - t0, OUT['C2_counts_per_face_pairs'], flush=True)

# D. cones at the points: E=0 and E=pi
D = {}
for (px, py) in POINTS:
    for E0, nm in ((0.0, 'E0'), (pi, 'Epi')):
        D[f'k=({px/pi:.2f}pi,{py/pi:.2f}pi),{nm}'] = cone_at(px, py, a, [lo, hi], E0)
OUT['D_cones'] = D
print('D', time.time() - t0, flush=True)

# E. dispersion along directions near each point: bound-mode E against |k|, both faces
Edisp = {}
for (px, py) in POINTS[:2]:
    for ang, nm in ((0, 'x'), (pi/2, 'y'), (pi/4, 'diag'), (3*pi/4, 'antidiag')):
        rows = []
        for q in (0.02, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6):
            kx, ky = px + q*np.cos(ang), py + q*np.sin(ang)
            modes, E, V, Ch, Us, res = modes_at(kx, ky, a, [lo, hi])
            # bound modes with the smallest |E| (nearest 0) and nearest pi, per face
            rec = {'q': q}
            for f in (0, 1):
                Es = [m['E'] for m in modes if m['face'] == f]
                near0 = sorted([e for e in Es if abs(e) < 1.0], key=abs)[:2]
                nearpi = sorted([e for e in Es if abs(wrap(e - pi)) < 1.0], key=lambda e: abs(wrap(e - pi)))[:2]
                rec[f'face{f}_near0'] = [round(e, 6) for e in near0]
                rec[f'face{f}_nearpi'] = [round(float(wrap(e - pi)), 6) for e in nearpi]
            # decay ratio of the first near-0 mode on face 0
            m0 = [m for m in modes if m['face'] == 0 and abs(m['E']) < 1.0]
            if m0:
                m = min(m0, key=lambda m: abs(m['E']))
                dens = decay(m['vec'], Ch, N, lo, 0)
                rec['face0_decay_ratio_plain'] = round(decay_ratio(dens, lo - 1, -1, N), 5)
            rows.append(rec)
        Edisp[f'point=({px/pi:.2f}pi,{py/pi:.2f}pi),direction={nm}'] = rows
OUT['E_dispersion'] = Edisp
print('E', time.time() - t0, flush=True)
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))

# F. other profiles at (0,0): which changes hold states
F = {}
def prof(name, a_, edges):
    modes, E, V, Ch, Us, res = modes_at(0.0, 0.0, a_, edges)
    near = [m for m in modes if abs(m['E']) < 0.3 or abs(wrap(m['E'] - pi)) < 0.3]
    rec = {'bound_modes_E_per_face': [[round(m['E'], 8) for m in modes if m['face'] == f] for f in range(len(edges))],
           'n_near0_or_pi': len(near)}
    # Gamma and Sz on the exact E=0 / pi bound modes of each face (subspace split)
    G = gamma(len(a_)); S = sz_full(len(a_))
    rec['cones'] = {}
    for E0, nm in ((0.0, 'E0'), (pi, 'Epi')):
        cs = cone_at(0.0, 0.0, a_, edges, E0, tol=1e-3)
        rec['cones'][nm] = {k: (v if not isinstance(v, dict) else {kk: v[kk] for kk in v if kk in ('n', 'Gamma_Sz_pairs', 'vx', 'vy', 'hand_Omega_dot_Gamma', 'Gamma_times_Sz')}) for k, v in cs.items()}
    F[name] = rec
    print('F', name, time.time() - t0, flush=True)
N = 120
base = 0.4
prof('slab -theta (control)', angle_profile(N, 'slab', base, 40, 80), [40, 80])
prof('one flipped plane (z=40)', angle_profile(N, 'plane', base, 40), [40, 41])
prof('outside 0.4, slab -0.7 (unequal, opposite sign)', angle_profile(N, 'slab', base, 40, 80, th2=0.7), [40, 80])
prof('outside 0.4, slab -0.2 (unequal, opposite sign)', angle_profile(N, 'slab', base, 40, 80, th2=0.2), [40, 80])
prof('outside 0.4, slab +0.8 (unequal, same sign)', angle_profile(N, 'raw', base, 40, 80, th2=0.8), [40, 80])
prof('outside 0.4, slab +0.1 (same sign)', angle_profile(N, 'raw', base, 40, 80, th2=0.1), [40, 80])
prof('outside 0.4, slab pi-0.4 (sine same, cosine flips)', angle_profile(N, 'raw', base, 40, 80, th2=pi - 0.4), [40, 80])
prof('outside 0.4, slab pi+0.4 (sine flips, cosine flips)', angle_profile(N, 'raw', base, 40, 80, th2=pi + 0.4), [40, 80])
prof('outside 0.4, slab -0.4+pi/2 (sine of one sign, a smaller one)', angle_profile(N, 'raw', base, 40, 80, th2=pi/2 + 0.3), [40, 80])
OUT['F_other_profiles'] = F
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))

# G. widening and sample k
G_ = {}
for (Nn, l0, l1) in ((120, 40, 80), (240, 40, 80), (240, 80, 160), (360, 60, 120)):
    a_ = angle_profile(Nn, 'slab', TH, l0, l1)
    rec = {}
    for (kx, ky) in ((0.0, 0.0), (0.3, 0.2), (pi/2, pi/2), (pi/2 + 0.2, pi/2)):
        modes, E, V, Ch, Us, res = modes_at(kx, ky, a_, [l0, l1])
        rec[f'k=({kx:.3f},{ky:.3f})'] = [[round(m['E'], 9) for m in modes if m['face'] == f] for f in (0, 1)]
    G_[f'N={Nn},slab={l0}..{l1-1}'] = rec
    print('G', Nn, time.time() - t0, flush=True)
OUT['G_widening'] = G_
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
print('done', time.time() - t0)
