"""Run 1441: slab with W = 0 on the map's body walk: particle against doubler under the fixed order."""
import json, sys
import numpy as np, sympy as sp
sys.path.insert(0, '../run1283')
from lib import build, eig_unitary, hands_density, angle_profile
out = {}
N, lo, hi = 120, 40, 80
rng = np.random.default_rng(1441)
ks = [(0.0, 0.0), (0.3, 0.2), (0.05, -0.04), (1.0, 0.5)] + [tuple(rng.uniform(-np.pi/2, np.pi/2, 2)) for _ in range(8)]
def spec(kx, ky, th):
    a = angle_profile(N, 'slab', th, lo, hi)
    U, Us, Ch = build(kx, ky, a)
    E, V, res = eig_unitary(Us)
    o = np.argsort(E)
    return E[o], V[:, o], Ch, res
def bound(E, V, Ch, th):
    """modes held at a face: more than 0.9 of the density within 12 planes of one of the two faces"""
    D = hands_density(V, Ch, N)
    win = np.zeros(N, bool)
    for e in (lo, hi):
        for j in range(-12, 12): win[(e + j) % N] = True
    sel = D[win].sum(0) > 0.9
    return E[sel], D[:, sel]
rows = []
for th in (0.4, 0.9):
    for (kx, ky) in ks:
        E1, V1, Ch, r1 = spec(kx, ky, th)
        E2, V2, _, r2 = spec(kx + np.pi/2, np.pi/2 - ky, th)
        d_spec = float(np.abs(E1 - E2).max())
        Eb1, D1 = bound(E1, V1, Ch, th); Eb2, D2 = bound(E2, V2, Ch, th)
        # densities of degenerate modes are basis dependent: compare the summed density per plane of each face-energy cluster
        same_n = len(Eb1) == len(Eb2)
        d_dens = float(np.abs(D1.sum(1) - D2.sum(1)).max()) if same_n and len(Eb1) else None
        # odd part on the face
        Em, Vm, _, _ = spec(-kx, -ky, th); Ey, Vy, _, _ = spec(kx, -ky, th)
        Ebm, _ = bound(Em, Vm, Ch, th); Eby, _ = bound(Ey, Vy, Ch, th)
        d_inv = float(np.abs(np.sort(Eb1) - np.sort(Ebm)).max()) if len(Ebm) == len(Eb1) and len(Eb1) else None
        d_my = float(np.abs(np.sort(Eb1) - np.sort(Eby)).max()) if len(Eby) == len(Eb1) and len(Eb1) else None
        pos = np.sort(Eb1[Eb1 >= -1e-12])
        rows.append({'theta': th, 'kx': round(float(kx), 6), 'ky': round(float(ky), 6), 'bound_modes': int(len(Eb1)), 'bound_modes_at_image': int(len(Eb2)),
                     'spectrum_diff_to_G_image': d_spec, 'bound_density_diff_per_plane': d_dens,
                     'face_E_diff_k_to_minus_k': d_inv, 'face_E_diff_ky_to_minus_ky': d_my,
                     'lowest_face_E': float(pos[0]) if len(pos) else None, 'residual': float(max(r1, r2))})
        print(rows[-1])
out['slab'] = rows
out['max'] = {k: max(r[k] for r in rows if r[k] is not None) for k in ('spectrum_diff_to_G_image', 'bound_density_diff_per_plane', 'face_E_diff_k_to_minus_k', 'face_E_diff_ky_to_minus_ky')}
print(out['max'])
# bulk: full-space odd part for comparison (no slab): E(k) vs E(-k) at kz summed: bulk band edge
a, b, c, t = sp.symbols('a b c t')
x, y, z = sp.pi/2 + t*a, sp.pi/2 + t*b, sp.pi/2 + t*c
r = sp.cos(x)*sp.cos(y)*sp.cos(z) + sp.sin(x)*sp.sin(y)*sp.sin(z)
ser = sp.expand(sp.series(1 - r**2, t, 0, 5).removeO())
out['doubler_expansion'] = {f't^{n}': str(sp.factor(ser.coeff(t, n))) for n in range(5)}
x, y, z = t*a, t*b, t*c
r0 = sp.cos(x)*sp.cos(y)*sp.cos(z) + sp.sin(x)*sp.sin(y)*sp.sin(z)
ser0 = sp.expand(sp.series(1 - r0**2, t, 0, 5).removeO())
out['particle_expansion'] = {f't^{n}': str(sp.factor(ser0.coeff(t, n))) for n in range(5)}
print(out['doubler_expansion']); print(out['particle_expansion'])
json.dump(out, open('results.json', 'w'), indent=1)
