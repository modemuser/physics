# sanity: does the gated Floquet operator advance a right-moving packet by about N*B places per period?
import sys, os
sys.dont_write_bytecode = True
sys.argv = ['x']
import numpy as np, json
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
spec = importlib.util.spec_from_file_location('run', os.path.join(HERE, 'run.py')); R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
out = {}
for kappa, yc in ((0.01, 50.0), (0.01, 100.0), (0.1, 15.0)):
    n, y, N, F = R.floquet('one', 800, kappa)
    sig = 12.0
    g = np.exp(-(y-yc)**2/(4*sig**2))*np.exp(1j*0.0*y)
    psi = np.zeros(2*n, complex)
    # right mover of the mass-zero walk: component 0 (moves right) ; use the k=0 eigen-state of the upper band approx: pure component 0
    psi[0::2] = g; psi /= np.linalg.norm(psi)
    c0 = np.sum(y*(abs(psi[0::2])**2+abs(psi[1::2])**2)); p = psi.copy()
    res = []
    for per in range(1, 4):
        p = F@p
        c = np.sum(y*(abs(p[0::2])**2+abs(p[1::2])**2)); res.append(float(c-c0))
    Nc = float(np.interp(yc, y, N)); out[f'kappa{kappa}_y{yc}'] = {'N_at_start': Nc, 'shift_after_1_2_3_periods': res, 'expected_if_clock_N': [Nc*R.B*k for k in (1, 2, 3)], 'norm': float(np.linalg.norm(p))}
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'check_wholecount.json'), 'w'), indent=1)
