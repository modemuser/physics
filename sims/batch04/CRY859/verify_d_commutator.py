"""Analyze the exact mechanism of the +-E0 ~= +-beta/2 zero-mode splitting at (0,0):
  1. Compute the non-Abelian 2x2 Berry Wilson loop around (0,0) for the degenerate (w, theta) pair
     (resolving the axis-crossing in verify_d_origin.py and confirming Berry eigenvalues (-1, -1), i.e., pi each).
  2. In the exact unitary continuum oscillator U_osc at (0,0) with [px, py] = i*beta, inspect the
     Fock-level (n=0, n=2) and (S8, Rev) composition of the +-E0 states, showing ~50% n=0 (S8=-1, Rev=-1)
     and ~48% n=2 (S8=+1, Rev=+1) hybridized by the A = Fy Fx != Fx Fy = B step ordering.
Does NOT import anything from sims/run1791/.
"""
import json
import numpy as np
from scipy.linalg import expm

Li = np.array([[0, -1, 0, 0],
               [1,  0, 0, 0],
               [0,  0, 0,-1],
               [0,  0, 1, 0]], dtype=float)
Lj = np.array([[0,  0,-1, 0],
               [0,  0, 0, 1],
               [1,  0, 0, 0],
               [0, -1, 0, 0]], dtype=float)
I4 = np.eye(4, dtype=complex)
S8 = np.full((8, 8), 0.25) - np.eye(8)
Rev = np.kron(np.array([[0, 1], [1, 0]], dtype=float), np.eye(4))

def V_k0(px, py):
    Fx = np.cos(px) * I4 - np.sin(px) * Li
    Fy = np.cos(py) * I4 - np.sin(py) * Lj
    D = np.zeros((8, 8), dtype=complex)
    D[:4, :4] = Fy @ Fx
    D[4:, 4:] = Fx @ Fy
    return Rev @ D @ S8

# 1. Non-Abelian 2x2 Wilson loop around (0,0) for the positive-energy (w, theta) pair
radius = 0.02
n_pts = 160
thetas = np.linspace(0.0, 2 * np.pi, n_pts + 1)

def get_pos_pair_basis(px, py):
    ev, vecs = np.linalg.eig(V_k0(px, py))
    ang = np.angle(ev)
    idx = np.where((ang > 0.2 * radius) & (ang < 2.5 * radius))[0]
    Q, _ = np.linalg.qr(vecs[:, idx])
    return Q

W_loop = np.eye(2, dtype=complex)
Q0 = get_pos_pair_basis(radius, 0.0)
Q_prev = Q0
for m in range(1, n_pts + 1):
    Q_cur = get_pos_pair_basis(radius * np.cos(thetas[m]), radius * np.sin(thetas[m]))
    # Unitary polar projection of overlap Q_prev^H Q_cur
    U_ov, _, Vh_ov = np.linalg.svd(Q_prev.conj().T @ Q_cur)
    W_loop = W_loop @ (U_ov @ Vh_ov)
    Q_prev = Q_cur
U_close, _, Vh_close = np.linalg.svd(Q_prev.conj().T @ Q0)
W_loop = W_loop @ (U_close @ Vh_close)
berry_eigs = np.linalg.eigvals(W_loop)
print("2x2 non-Abelian Wilson loop eigenvalues around (0,0):", np.round(berry_eigs, 6))
print("Berry phases / pi around (0,0):", np.round(np.angle(berry_eigs) / np.pi, 6))

# 2. Fock-space hybridization of +-E0 in exact unitary continuum oscillator at (0,0)
M = 60
beta = 2 * np.pi / 240
a = np.diag(np.sqrt(np.arange(1, M)), 1)
ad = a.T
px = np.sqrt(beta / 2.0) * (a + ad)
py = 1j * np.sqrt(beta / 2.0) * (ad - a)
Fx = expm(1j * np.kron(px, 1j * Li))
Fy = expm(1j * np.kron(py, 1j * Lj))

D = np.zeros((8 * M, 8 * M), dtype=complex)
D[:4 * M, :4 * M] = Fy @ Fx
D[4 * M:, 4 * M:] = Fx @ Fy

S_fb = np.zeros((8 * M, 8 * M), dtype=complex)
S_fb[:4 * M, :4 * M] = np.kron(np.eye(M), S8[:4, :4])
S_fb[:4 * M, 4 * M:] = np.kron(np.eye(M), S8[:4, 4:])
S_fb[4 * M:, :4 * M] = np.kron(np.eye(M), S8[4:, :4])
S_fb[4 * M:, 4 * M:] = np.kron(np.eye(M), S8[4:, 4:])
R_fb = np.kron(np.array([[0, 1], [1, 0]], dtype=float), np.eye(4 * M))

U_osc = R_fb @ D @ S_fb
evals, evecs = np.linalg.eig(U_osc)
ang = np.angle(evals)

fock_summary = {}
for label, target in [('plus_E0', 0.0129655), ('minus_E0', -0.0129655)]:
    idx = int(np.argmin(np.abs(ang - target)))
    v = evecs[:, idx]
    v = v / np.linalg.norm(v)
    E_val = float(ang[idx])
    s8_tot = float(np.real(v.conj() @ S_fb @ v))
    rev_tot = float(np.real(v.conj() @ R_fb @ v))
    vf = v[:4 * M].reshape(M, 4)
    vb = v[4 * M:].reshape(M, 4)
    wn = np.sum(np.abs(vf)**2 + np.abs(vb)**2, axis=1)
    levels = []
    print(f"\nState {label}: E={E_val:.7f} (E/beta={E_val/beta:.5f}), <S8>={s8_tot:+.4f}, <Rev>={rev_tot:+.4f}")
    for n in range(6):
        vn = np.concatenate([vf[n], vb[n]])
        w = float(wn[n])
        if w > 1e-6:
            s8n = float(np.real(vn.conj() @ S8 @ vn) / w)
            revn = float(np.real(vn.conj() @ Rev @ vn) / w)
        else:
            s8n, revn = 0.0, 0.0
        levels.append({'n': n, 'weight': round(w, 6), 'S8': round(s8n, 4), 'Rev': round(revn, 4)})
        if w > 1e-4:
            print(f"  Fock n={n}: weight={w:.6f}, S8={s8n:+.4f}, Rev={revn:+.4f}")
    fock_summary[label] = {
        'E': E_val,
        'E_over_beta': E_val / beta,
        'S8_total': s8_tot,
        'Rev_total': rev_tot,
        'fock_levels': levels,
    }

out = {
    'wilson_loop_00_eigs_real_imag': [[float(z.real), float(z.imag)] for z in berry_eigs],
    'wilson_loop_00_berry_over_pi': [float(x) for x in np.angle(berry_eigs) / np.pi],
    'fock_hybridization_Qp240': fock_summary,
}
with open('<local-path>', 'w') as f:
    json.dump(out, f, indent=2)
print("\nSaved verify_d_commutator.json")
