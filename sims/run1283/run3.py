"""Run 1283, third script: widths of the stretch, the angle plus pi case, speeds for unequal turns. k = (0,0) unless said."""
import json, sys, time
import numpy as np
sys.path.insert(0, '<local-path>')
from lib import *
exec(open('<local-path>').read())
pi = np.pi; t0 = time.time(); OUT = {}
N = 120
# (a) width l of the stretch of angle -0.4 (outside +0.4): the states in the gaps at k = 0
A = {}
for l in (1, 2, 3, 4, 6, 8, 12, 20, 40):
    a = angle_profile(N, 'slab', 0.4, 40, 40 + l)
    U, Us, Ch = build(0, 0, a); E, V, res = eig_unitary(Us)
    ing = sorted([float(e) for e in E if abs(e) < 0.39 or abs(wrap(e - pi)) < 0.39], key=lambda e: abs(e))
    # energies measured from 0 for the near-0 group and from pi for the near-pi group
    near0 = sorted([round(float(e), 7) for e in E if abs(e) < 0.39])
    nearpi = sorted([round(float(wrap(e - pi)), 7) for e in E if abs(wrap(e - pi)) < 0.39])
    A[f'l={l}'] = {'near0': near0, 'nearpi_minus_pi': nearpi}
OUT['A_width'] = A
print('A', time.time() - t0, flush=True)
# (b) angle pi + 0.4 on the slab: dispersion of the states at 0 near k = 0 along x
B = {}
a = angle_profile(N, 'raw', 0.4, 40, 80, th2=pi + 0.4)
for q in (0.0, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5):
    U, Us, Ch = build(q, 0, a); E, V, res = eig_unitary(Us)
    B[f'q={q}'] = {'near0': sorted([round(float(e), 8) for e in E if abs(e) < 0.39]), 'nearpi_minus_pi': sorted([round(float(wrap(e - pi)), 8) for e in E if abs(wrap(e - pi)) < 0.39])}
OUT['B_angle_pi_plus_0.4_dispersion_x'] = B
print('B', time.time() - t0, flush=True)
# (c) speeds for unequal turns of opposite sign: v against cos(sqrt(a_out a_in))
C = {}
for (ao, ai) in ((0.4, 0.7), (0.4, 0.2), (0.4, 0.3), (0.8, 0.5), (1.0, 0.2), (0.3, 0.3)):
    a = angle_profile(N, 'slab', ao, 40, 80, th2=ai)
    d = 1e-5
    U, Us, Ch = build(0, 0, a); E, V, res = eig_unitary(Us)
    idx = np.where(np.abs(E) < 1e-3)[0]
    parts = split_by_face(V[:, idx], N, [40, 80], 10)
    Vf = parts[0][0]
    _, Ux1, _ = build(d, 0, a); _, Ux0, _ = build(-d, 0, a)
    dU = (Ux1 - Ux0)/(2*d); H = 1j*(Vf.conj().T @ dU @ Vf); H = (H + H.conj().T)/2
    v = float(np.sqrt(np.trace(H @ H).real/2))
    # decay of the face-0 states on the plain side and on the slab side
    dens = hands_density(Vf, Ch, N).sum(1)
    rp = float(np.exp(np.polyfit(np.arange(3, 11), np.log(dens[[(39 - j) % N for j in range(3, 11)]] + 1e-300), 1)[0]))
    rs = float(np.exp(np.polyfit(np.arange(3, 11), np.log(dens[[(40 + j) % N for j in range(3, 11)]] + 1e-300), 1)[0]))
    C[f'out={ao},in=-{ai}'] = {'n_states_face0': int(Vf.shape[1]), 'v': v, 'cos(sqrt(out*in))': float(np.cos(np.sqrt(ao*ai))),
        'v_minus_that': v - float(np.cos(np.sqrt(ao*ai))), 'decay_plain': rp, 'line_formula_out': (1 - np.sin(ao))/(1 + np.sin(ao)),
        'decay_slab': rs, 'line_formula_in': (1 - np.sin(ai))/(1 + np.sin(ai))}
OUT['C_unequal_turn_speeds'] = C
print('C', time.time() - t0, flush=True)
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
print('done')
