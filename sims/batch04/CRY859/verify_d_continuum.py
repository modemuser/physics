"""Continuum-oscillator verification for single cones of V* at k_z = 0:
  - (0, 0) / (pi, pi): gives +-E_0 ~= +-beta/2 and split integer ladder ~ sqrt(2*beta*n)
  - (pi, 0) / (0, pi): gives half-integer ladder sqrt(2*beta*(n+1/2)) (Rev=+1, S8=-1)
  - (+-pi/2, +-pi/2): gives half-integer ladder sqrt(2*beta*(n+1/2)) (Rev=0, S8=-1)
  - Symmetric ordering A=B=F_x^{1/2} F_y F_x^{1/2} at (0,0): eliminates +-E_0 and n=1 splitting
  - Also checks E=pi light band at (0,0) -> pi +- 0.1608744 (half-integer ladder).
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
S8 = np.full((8, 8), 0.25) - np.eye(8)

def run_cone_osc(px0, py0, beta, M=60, symmetric_order=False):
    a = np.diag(np.sqrt(np.arange(1, M)), 1)
    ad = a.T
    px = px0 * np.eye(M) + np.sqrt(beta / 2.0) * (a + ad)
    py = py0 * np.eye(M) + 1j * np.sqrt(beta / 2.0) * (ad - a)
    if not symmetric_order:
        Fx = expm(1j * np.kron(px, 1j * Li))
        Fy = expm(1j * np.kron(py, 1j * Lj))
        A = Fy @ Fx
        B = Fx @ Fy
    else:
        Fxh = expm(0.5j * np.kron(px, 1j * Li))
        Fy0 = expm(1j * np.kron(py, 1j * Lj))
        A = Fxh @ Fy0 @ Fxh
        B = A
    D = np.zeros((8 * M, 8 * M), dtype=complex)
    D[:4 * M, :4 * M] = A
    D[4 * M:, 4 * M:] = B
    S_fb = np.zeros((8 * M, 8 * M), dtype=complex)
    S_fb[:4 * M, :4 * M] = np.kron(np.eye(M), S8[:4, :4])
    S_fb[:4 * M, 4 * M:] = np.kron(np.eye(M), S8[:4, 4:])
    S_fb[4 * M:, :4 * M] = np.kron(np.eye(M), S8[4:, :4])
    S_fb[4 * M:, 4 * M:] = np.kron(np.eye(M), S8[4:, 4:])
    R_fb = np.kron(np.array([[0, 1], [1, 0]], dtype=float), np.eye(4 * M))
    U = R_fb @ D @ S_fb
    ang = np.angle(np.linalg.eigvals(U))
    pos0 = np.sort(ang[(ang >= 1e-6) & (ang < 0.35)])
    # Also near pi (offset from pi, >= 0)
    off_pi = np.angle(-np.exp(1j * ang))
    pos_pi = np.sort(off_pi[(off_pi >= 1e-6) & (off_pi < 0.35)])
    n_zero = int(np.sum(np.abs(ang) < 1e-6))
    n_pi = int(np.sum(np.abs(off_pi) < 1e-6))
    return pos0, pos_pi, n_zero, n_pi

out = {}
for Qp in (240, 480):
    beta = 2 * np.pi / Qp
    print(f"\n=== Continuum oscillator at Qp={Qp} (beta={beta:.7f}) ===")
    res_q = {}
    for name, px0, py0, sym in [
        ('(0,0)_Vstar', 0.0, 0.0, False),
        ('(pi,pi)_Vstar', np.pi, np.pi, False),
        ('(pi,0)_Vstar', np.pi, 0.0, False),
        ('(pi/2,pi/2)_Vstar', np.pi / 2, np.pi / 2, False),
        ('(0,0)_symmetric', 0.0, 0.0, True),
    ]:
        p0, ppi, nz, npi = run_cone_osc(px0, py0, beta, M=70 if Qp == 480 else 60, symmetric_order=sym)
        # Keep only well-converged lowest levels (below Fock boundary effects)
        print(f"  {name:18s}: n_zero={nz}, near0={np.round(p0[:6], 7).tolist()}, near_pi={np.round(ppi[:4], 7).tolist()}")
        res_q[name] = {
            'n_zero': nz,
            'n_pi': npi,
            'near0': [float(round(x, 8)) for x in p0[:8]],
            'near_pi': [float(round(x, 8)) for x in ppi[:6]],
        }
    out[str(Qp)] = res_q

with open('<local-path>', 'w') as f:
    json.dump(out, f, indent=2)
print("\nSaved verify_d_continuum.json")
