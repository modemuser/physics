import numpy as np
pi=np.pi
def wrap(x): return np.angle(np.exp(1j*x))
def wrapseq(E):
    # make the sequence increasing by adding 2 pi after the cut (differences used for clustering only)
    out = E.copy()
    for i in range(1, len(out)):
        while out[i] < out[i-1] - 1e-12: out[i] += 2*np.pi
    return out

# ------------------------------------------------------------------ analysis helpers
def modes_at(kx, ky, a, edges, w=8, tol=1e-7, thr=0.7):
    """eigenmodes of the symmetric-frame step; returns list of dicts for modes bound to each face (edge)."""
    N = len(a)
    U, Us, Ch = build(kx, ky, a)
    E, V, res = eig_unitary(Us)
    order = np.argsort(E); E = E[order]; V = V[:, order]
    # start the circle at the largest gap, so a cluster at +-pi is not cut in two
    gp = np.diff(np.concatenate([E, [E[0] + 2*np.pi]])); s0 = (int(np.argmax(gp)) + 1) % len(E)
    E = np.concatenate([E[s0:], E[:s0] + 2*np.pi*(E[:s0] < E[s0])*0]); V = np.concatenate([V[:, s0:], V[:, :s0]], axis=1)
    E = wrapseq(E)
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
                out.append(dict(face=fi, E=float(wrap(np.mean(E[i:j]))), weight=float(ev[q]), vec=vec))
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

