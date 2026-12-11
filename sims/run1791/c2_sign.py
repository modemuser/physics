"""C2b. Is the Landau spectrum symmetric under E -> -E (negative side), and the zero-mode shift's sign with the sign of B."""
import numpy as np, json, sys
sys.argv = ['x']
exec(open('c2_landau.py').read().split('res = {}')[0])
out = {}
for Qp in (120, 240):
    for sgn in (1, -1):
        beta = sgn*2*np.pi/Qp
        ph = np.angle(np.linalg.eigvals(U_mag(Qp, beta)))
        sm = np.sort(ph[np.abs(ph) < 0.2])
        v = np.round(sm[np.abs(sm) > 1e-9], 6)
        u, c = np.unique(v, return_counts=True)
        print('Qp', Qp, 'sign of B', sgn, ' levels |E|<0.2 (nonzero):', list(zip(u.tolist(), c.tolist())), ' zero count', int((np.abs(sm) < 1e-9).sum()))
        out[f'{Qp}_{sgn}'] = list(zip(u.tolist(), c.tolist()))
json.dump(out, open('c2_sign.json', 'w'), indent=1)
