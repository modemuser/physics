"""Run 1283: edge states of the body (DiracWalk.latticeStep) on a slab of planes in z where the flip angle changes sign.
numpy only, no random numbers. Walk and checks are in lib.py. One round."""
import json, sys, time
import numpy as np
sys.path.insert(0, '<local-path>')
from lib import *

pi = np.pi
OUT = {}
t0 = time.time()

def wrap(x): return np.angle(np.exp(1j*x))

# ------------------------------------------------------------------ analysis helpers
def modes_at(kx, ky, a, edges, w=8, tol=1e-7, thr=0.7):
    """eigenmodes of the symmetric-frame step; returns list of dicts for modes bound to each face (edge)."""
    N = len(a)
    U, Us, Ch = build(kx, ky, a)
    E, V, res = eig_unitary(Us)
    order = np.argsort(E); E = E[order]; V = V[:, order]
    out = []
    i = 0
    while i < len(E):
        j = i + 1
        while j < len(E) and abs(E[j] - E[i]) < tol: j += 1
        Vc = V[:, i:j]
        for fi, e in enumerate(edges):
            win = faces_of(N, [e], w)[0]
            P = window_proj(Vc, N, win)
            ev, R = np.linalg.eigh(P)
            for q in np.where(ev > thr)[0]:
                vec = Vc @ R[:, q]
                out.append(dict(face=fi, E=float(np.mean(E[i:j])), weight=float(ev[q]), vec=vec))
        i = j
    return out, E, V, Ch, Us, res

def decay(vec, Ch, N, e, side):
    """per-plane ratio of |psi|^2 (original frame) away from face e: side 'plain' or 'slab'; fit over distance 3..10.
    plain side of an edge: the side where the angle is the outer one. Returns decay ratio per plane (<1 is decaying)."""
    psi = Ch @ vec
    d = np.abs(psi)**2
    dens = d[:2*N].reshape(N, 2).sum(1) + d[2*N:].reshape(N, 2).sum(1)
    return dens

def decay_ratio(dens, e, direction, N):
    js = np.arange(3, 11)
    zs = [(e + direction*j) % N for j in js]
    y = np.log(dens[zs] + 1e-300)
    return float(np.exp(np.polyfit(js, y, 1)[0]))

# ------------------------------------------------------------------ A. checks of the walk
def checks():
    N = 120; a = angle_profile(N, 'slab', 0.4, 40, 80)
    U, Us, Ch, W1, W2 = build(0.3, 0.7, a, parts=True)
    G = gamma(N); S = sz_full(N)
    r = {}
    r['unitary_err'] = float(np.max(np.abs(U @ U.conj().T - np.eye(4*N))))
    r['W2W1_minus_1'] = float(np.max(np.abs(W2 @ W1 - np.eye(2*N))))
    r['Gamma_Us_Gamma_minus_UsDagger'] = float(np.max(np.abs(G @ Us @ G - Us.conj().T)))
    r['Sz_commutes_with_flip'] = float(np.max(np.abs(S @ Ch - Ch @ S)))
    E, V, res = eig_unitary(Us); r['eig_residual'] = float(res)
    _, Us2, _ = build(0.3 + pi, 0.7, a); E2, _, _ = eig_unitary(Us2)
    r['spectrum_kx_plus_pi_is_shift_by_pi'] = float(np.max(np.abs(np.sort(wrap(E + pi)) - np.sort(E2))))
    _, Us3, _ = build(0.3 + pi, 0.7 + pi, a); E3, _, _ = eig_unitary(Us3)
    r['spectrum_kx_ky_plus_pi_same'] = float(np.max(np.abs(np.sort(E) - np.sort(E3))))
    # plain walk against DiracWalk.dirac3_dispersion for one angle: cos E = cos a * r, r = cx cy cz + sx sy sz
    Np = 60; th = 0.4; kx, ky = 0.3, 0.7
    _, Usp, _ = build(kx, ky, np.full(Np, th)); Ep, _, _ = eig_unitary(Usp)
    kz = 2*pi*np.arange(Np)/Np
    rr = np.cos(kx)*np.cos(ky)*np.cos(kz) + np.sin(kx)*np.sin(ky)*np.sin(kz)
    rr2 = np.cos(kx)*np.cos(ky)*np.cos(kz) - np.sin(kx)*np.sin(ky)*np.sin(kz)
    f = lambda q: np.sort(np.concatenate([np.arccos(np.cos(th)*q), -np.arccos(np.cos(th)*q)]*2))
    r['plain_cosE_eq_cos_a_times_r_max_dev'] = float(min(np.max(np.abs(np.sort(Ep) - f(rr))), np.max(np.abs(np.sort(Ep) - f(rr2)))))
    return r
OUT['A_checks'] = checks()
print('A done', time.time() - t0, flush=True)

# ------------------------------------------------------------------ cone at a point: effective Hamiltonian, hand
def cone_at(kx, ky, a, edges, E0, w=10, tol=1e-4, d=1e-5):
    N = len(a)
    U, Us, Ch = build(kx, ky, a)
    E, V, res = eig_unitary(Us)
    idx = np.where(np.abs(wrap(E - E0)) < tol)[0]
    G = gamma(N); S = sz_full(N)
    _, Ux1, _ = build(kx + d, ky, a); _, Ux0, _ = build(kx - d, ky, a)
    _, Uy1, _ = build(kx, ky + d, a); _, Uy0, _ = build(kx, ky - d, a)
    dUx = (Ux1 - Ux0)/(2*d); dUy = (Uy1 - Uy0)/(2*d)
    lam = np.exp(1j*E0)
    res_faces = {'n_states_total_near_E0': int(len(idx))}
    if len(idx) == 0: return res_faces
    parts = split_by_face(V[:, idx], N, edges, w)
    for fi, (Vf, ev) in enumerate(parts):
        n = Vf.shape[1]
        rec = {'n': int(n), 'window_weights': [round(float(x), 5) for x in ev]}
        if n == 0: res_faces[f'face{fi}'] = rec; continue
        M = Vf.conj().T @ (G + 0.37*S) @ Vf; _, R = np.linalg.eigh(M); Vj = Vf @ R
        gz = np.real(np.einsum('ij,ij->j', Vj.conj(), G @ Vj)); sz = np.real(np.einsum('ij,ij->j', Vj.conj(), S @ Vj))
        rec['Gamma_Sz_pairs'] = [[round(float(g), 4), round(float(s), 4)] for g, s in zip(gz, sz)]
        rec['Gamma_sum'] = round(float(gz.sum()), 4); rec['Sz_sum'] = round(float(sz.sum()), 4)
        rec['Gamma_times_Sz'] = [round(float(g*s), 4) for g, s in zip(gz, sz)]
        Hx = 1j*(Vj.conj().T @ dUx @ Vj)/lam; Hy = 1j*(Vj.conj().T @ dUy @ Vj)/lam
        Hx = (Hx + Hx.conj().T)/2; Hy = (Hy + Hy.conj().T)/2
        rec['speeds_eig_Hx'] = [round(float(x), 5) for x in np.linalg.eigvalsh(Hx)]
        rec['speeds_eig_Hy'] = [round(float(x), 5) for x in np.linalg.eigvalsh(Hy)]
        if n == 2:
            vx = np.sqrt(abs(np.trace(Hx @ Hx).real/2)); vy = np.sqrt(abs(np.trace(Hy @ Hy).real/2))
            Om = -1j*(Hx @ Hy - Hy @ Hx)/(2*vx*vy)
            Gv = Vj.conj().T @ G @ Vj; Sv = Vj.conj().T @ S @ Vj
            rec['anticommutator_Hx_Hy_norm'] = round(float(np.linalg.norm(Hx @ Hy + Hy @ Hx)), 6)
            rec['Gamma_anticommutes_with_Hx'] = round(float(np.linalg.norm(Gv @ Hx + Hx @ Gv)), 6)
            rec['vx'] = round(float(vx), 6); rec['vy'] = round(float(vy), 6)
            rec['Omega_eigs'] = [round(float(x), 4) for x in np.linalg.eigvalsh((Om + Om.conj().T)/2)]
            rec['hand_Omega_dot_Gamma'] = round(float(np.trace(Om @ Gv).real/2), 4)   # +-1: sign of the cone's winding relative to Gamma
            rec['hand_Omega_dot_Sz'] = round(float(np.trace(Om @ Sv).real/2), 4)
            rec['hand_Gamma_Sz_product_trace'] = round(float(np.trace(Gv @ Sv).real/2), 4)
        res_faces[f'face{fi}'] = rec
    return res_faces

# ------------------------------------------------------------------ B. k = 0, four angles, sizes
def k0_table():
    out = {}
    for th in (0.2, 0.4, 0.8, 1.2):
        for (N, lo, hi) in ((120, 40, 80), (240, 40, 80), (240, 80, 160), (360, 60, 120)):
            a = angle_profile(N, 'slab', th, lo, hi)
            key = f'theta={th},N={N},slab={lo}..{hi - 1}'
            rec = {}
            for E0, nm in ((0.0, 'E0'), (pi, 'Epi')):
                rec[nm] = cone_at(0.0, 0.0, a, [lo, hi], E0)
            # decay ratio of |psi|^2 per plane for the E=0 modes of face at edge lo, plain side and slab side
            modes, E, V, Ch, Us, res = modes_at(0, 0, a, [lo, hi])
            rat = []
            for m in modes:
                if abs(m['E']) < 1e-4 and m['face'] == 0:
                    dens = decay(m['vec'], Ch, N, lo, 0)
                    rat.append([decay_ratio(dens, lo - 1, -1, N), decay_ratio(dens, lo, +1, N)])
            rec['E0_face0_decay_ratio_plain_slab'] = [[round(x, 6) for x in r_] for r_ in rat]
            rec['line_formula_(1-sin)/(1+sin)'] = round((1 - np.sin(th))/(1 + np.sin(th)), 6)
            rec['cos_theta'] = round(float(np.cos(th)), 6)
            out[key] = rec
        print('B theta', th, time.time() - t0, flush=True)
    return out
OUT['B_k0'] = k0_table()

# ------------------------------------------------------------------ C. scan over (kx, ky) in [-pi/2, pi/2]^2
def scan(th=0.4, N=120, lo=40, hi=80, M=16):
    a = angle_profile(N, 'slab', th, lo, hi)
    ks = -pi/2 + (pi/M)*np.arange(M + 1)
    rows = []
    for kx in ks:
        for ky in ks:
            modes, E, V, Ch, Us, res = modes_at(kx, ky, a, [lo, hi])
            rec = dict(kx=round(float(kx/pi), 5), ky=round(float(ky/pi), 5),
                       faces=[sorted([round(m['E'], 6) for m in modes if m['face'] == f]) for f in (0, 1)],
                       gaps_bulk_min_absE=round(float(np.min(np.abs(E))), 5))
            rows.append(rec)
    return rows
OUT['C_scan_theta0.4_N120'] = scan()
print('C done', time.time() - t0, flush=True)

# ------------------------------------------------------------------ D. other massless in-plane points: find from the scan
def find_zero_points(rows):
    pts = []
    for r_ in rows:
        for f in (0, 1):
            for E in r_['faces'][f]:
                if abs(E) < 1e-4 or abs(abs(E) - pi) < 1e-4:
                    pts.append((r_['kx'], r_['ky'], f, E))
    return pts
zp = find_zero_points(OUT['C_scan_theta0.4_N120'])
OUT['D_points_with_face_mode_at_0_or_pi_in_scan'] = sorted({(x, y, round(abs(E) // 1.0 > 0 and 1 or 0)) for x, y, f, E in zp})
print('zero points', OUT['D_points_with_face_mode_at_0_or_pi_in_scan'], flush=True)
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
