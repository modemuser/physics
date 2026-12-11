"""Inspect the exact effective Hamiltonians near E = 0 at the Dirac cones of V*(2*px, 2*py, 0),
especially (0,0) (5-dim subspace: flat + w + theta), (pi,0) (theta), and (pi/2, pi/2) (theta),
and inspect the magnetic eigenstates of E=0 and +-E0!
"""
import json
import numpy as np

Li = np.array([[0, -1, 0, 0],
               [1,  0, 0, 0],
               [0,  0, 0,-1],
               [0,  0, 1, 0]], dtype=float)
Lj = np.array([[0,  0,-1, 0],
               [0,  0, 0, 1],
               [1,  0, 0, 0],
               [0, -1, 0, 0]], dtype=float)
Lk = np.array([[0,  0, 0,-1],
               [0,  0,-1, 0],
               [0,  1, 0, 0],
               [1,  0, 0, 0]], dtype=float)
L_mats = [Li, Lj, Lk]
I4 = np.eye(4, dtype=complex)
S8 = np.full((8, 8), 0.25) - np.eye(8)
Rev = np.kron(np.array([[0, 1], [1, 0]], dtype=float), np.eye(4))

def V_k0(px, py):
    Fx = np.cos(px) * I4 - np.sin(px) * Li
    Fy = np.cos(py) * I4 - np.sin(py) * Lj
    A = Fy @ Fx
    B = Fx @ Fy
    D = np.zeros((8, 8), dtype=complex)
    D[:4, :4] = A
    D[4:, 4:] = B
    return Rev @ D @ S8

print("=" * 70)
print("1. Eigenspaces at (0, 0), (pi, 0), and (pi/2, pi/2) at B = 0")
print("=" * 70)

for label, px0, py0 in [("(0,0)", 0.0, 0.0), ("(pi,pi)", np.pi, np.pi),
                        ("(pi,0)", np.pi, 0.0), ("(pi/2,pi/2)", np.pi/2, np.pi/2)]:
    V0 = V_k0(px0, py0)
    ev, vecs = np.linalg.eig(V0)
    ang = np.angle(ev)
    idx0 = np.where(np.abs(ang) < 1e-6)[0]
    Q0 = vecs[:, idx0]
    # Orthonormalize Q0
    Q0, _ = np.linalg.qr(Q0)
    # Effective H_1 = -i (Q0^H dV/dpx Q0 * dpx + Q0^H dV/dpy Q0 * dpy)
    eps = 1e-7
    Vx = (V_k0(px0 + eps, py0) - V_k0(px0 - eps, py0)) / (2 * eps)
    Vy = (V_k0(px0, py0 + eps) - V_k0(px0, py0 - eps)) / (2 * eps)
    Hx = -1j * Q0.conj().T @ Vx @ Q0
    Hy = -1j * Q0.conj().T @ Vy @ Q0
    # Check commutator [Hx, Hy] and quadratic commutator [[Vx, Vy]]!
    # Also check S8 and Rev in Q0 basis:
    S8_0 = Q0.conj().T @ S8 @ Q0
    Rev_0 = Q0.conj().T @ Rev @ Q0
    print(f"\nCone {label}: dim(E=0) = {len(idx0)}")
    print(f"  S8 eigenvalues in E=0 subspace: {np.round(np.linalg.eigvalsh(S8_0), 4)}")
    print(f"  Rev eigenvalues in E=0 subspace: {np.round(np.linalg.eigvalsh(Rev_0), 4)}")
    # Test H(phi) = cos(phi) Hx + sin(phi) Hy eigenvalues at phi=0.23
    phi = 0.23
    Hphi = np.cos(phi) * Hx + np.sin(phi) * Hy
    print(f"  Linear slopes at phi=0.23: {np.round(np.linalg.eigvalsh(Hphi), 5)}")
    # Check if Hx, Hy leave S8=-1 or Rev=+1 invariant!
    # Diagonalize S8_0 first to split S8=+1 vs S8=-1
    es8, vs8 = np.linalg.eigh(S8_0)
    Hx_s = vs8.conj().T @ Hx @ vs8
    Hy_s = vs8.conj().T @ Hy @ vs8
    print("  In S8-eigenbasis (evals:", np.round(es8, 2), "):")
    print("  max |Hx| coupling between S8=+1 and S8=-1:", np.max(np.abs(Hx_s[es8 > 0][:, es8 < 0])) if np.any(es8 > 0) else 0)
    print("  max |Hy| coupling between S8=+1 and S8=-1:", np.max(np.abs(Hy_s[es8 > 0][:, es8 < 0])) if np.any(es8 > 0) else 0)
    # Check if there is an O(beta) commutator term in V_mag!
    # At O(p^2) in V_k0(px, py): Fy*Fx = (1 - px Li - py Lj + px py Lj Li + ...), while Fx*Fy has + px py Li Lj!
    # When [px, py] = -i beta (since py_kin = ky - beta X, [X, -i d/dX] = i => [px, py] = i beta!),
    # symmetrized vs antisymmetrized px*py gives +- i beta/2 * [Li, Lj] = +- i beta Lk!!
    # Let's compute the exact magnetic O(beta) matrix in Q0:
    # V_mag at O(1, beta) = Rev @ (D_0 + (beta/2) * diag(-i*[Li,Lj]? or check numerically from V(px,py) second partials!))
    V_xy = (V_k0(px0 + eps, py0 + eps) - V_k0(px0 + eps, py0 - eps) - V_k0(px0 - eps, py0 + eps) + V_k0(px0 - eps, py0 - eps)) / (4 * eps**2)
    # Wait: V_k0 replaces px*py by symmetric (px py + py px)/2, whereas Fy*Fx has py*px and Fx*Fy has px*py!
    # In Landau-y gauge, Fx = Pi+ T_-x + Pi- T_+x, Fy = Pi+ e^{i beta X} + Pi- e^{-i beta X}.
    # Wait: let's just diagonalize V_k0 with a Zeeman-like O(beta) term or check the actual Qp=240 zero/near-zero eigenstates!

# Now check the actual Qp=240 eigenstates at E=0 (flat band), E=+0.0129655, E=-0.0129655,
# AND check whether changing Fy*Fx and Fx*Fy ordering to symmetric (Fy*Fx + Fx*Fy)/2? No, that's not unitary,
# or check 1-step-per-axis V_sym = Rev D_sym S8 vs A=FyFx, B=FxFy!
# First let's inspect the 480 states at E=0 and the states at +-E0 in Qp=240!
Pi_plus = [0.5 * (I4 - 1j * La) for La in L_mats]
Pi_minus = [0.5 * (I4 + 1j * La) for La in L_mats]

def build_U_mag(Qp, beta, Kx=0.0, ky=0.0):
    Fx = np.zeros((4 * Qp, 4 * Qp), dtype=complex)
    Fy = np.zeros((4 * Qp, 4 * Qp), dtype=complex)
    for X in range(Qp):
        Xm = (X - 1) % Qp
        Xp = (X + 1) % Qp
        ph_m = np.exp(-1j * Kx) if X == 0 else 1.0
        ph_p = np.exp(1j * Kx) if X == Qp - 1 else 1.0
        Fx[4 * X:4 * X + 4, 4 * Xm:4 * Xm + 4] += Pi_plus[0] * ph_m
        Fx[4 * X:4 * X + 4, 4 * Xp:4 * Xp + 4] += Pi_minus[0] * ph_p
        ey = np.exp(1j * beta * X)
        Fy[4 * X:4 * X + 4, 4 * X:4 * X + 4] += Pi_plus[1] * ey * np.exp(-1j * ky) + Pi_minus[1] * np.conj(ey) * np.exp(1j * ky)
    A = Fy @ Fx
    B = Fx @ Fy
    S_full = np.zeros((8 * Qp, 8 * Qp), dtype=complex)
    for X in range(Qp):
        sf = slice(4 * X, 4 * X + 4)
        sb = slice(4 * Qp + 4 * X, 4 * Qp + 4 * X + 4)
        S_full[sf, sf] = S8[:4, :4]
        S_full[sf, sb] = S8[:4, 4:]
        S_full[sb, sf] = S8[4:, :4]
        S_full[sb, sb] = S8[4:, 4:]
    D = np.zeros((8 * Qp, 8 * Qp), dtype=complex)
    D[:4 * Qp, :4 * Qp] = A
    D[4 * Qp:, 4 * Qp:] = B
    Rev_full = np.zeros((8 * Qp, 8 * Qp), dtype=complex)
    Rev_full[:4 * Qp, 4 * Qp:] = np.eye(4 * Qp)
    Rev_full[4 * Qp:, :4 * Qp] = np.eye(4 * Qp)
    return Rev_full @ D @ S_full, S_full, Rev_full

Qp = 120
beta = 2 * np.pi / Qp
U, S_full, Rev_full = build_U_mag(Qp, beta)
ev, vecs = np.linalg.eig(U)
ang = np.angle(ev)

n_zero = int(np.sum(np.abs(ang) < 1e-8))
n_pi = int(np.sum(np.abs(np.abs(ang) - np.pi) < 1e-8))
print(f"\nQp={Qp}: exact E=0 count = {n_zero}, exact E=pi count = {n_pi}")

# Look at the S8 trace on the exact E=0 subspace!
idx_z = np.where(np.abs(ang) < 1e-8)[0]
Qz, _ = np.linalg.qr(vecs[:, idx_z])
S8_z_evals = np.linalg.eigvalsh(Qz.conj().T @ S_full @ Qz)
print(f"E=0 subspace: sum(S8) = {np.sum(S8_z_evals):.4f}, min/max S8 evals = {S8_z_evals[0]:.4f}, {S8_z_evals[-1]:.4f}")
print(f"  count S8 > 0.99: {np.sum(S8_z_evals > 0.99)}, count S8 < -0.99: {np.sum(S8_z_evals < -0.99)}")

# Now check what happens to the Berry phase of the TWO bands at (0, 0) when we separate w and theta cleanly!
#Wait: at (0,0), S8 = -1 subspace has dim 4 (two w modes, two theta modes).
# Wait: at (0,0), does S8 = -1 have dim 4 or dim 3? Look at the printed S8 eigenvalues above!
# Also check Berry phase around (0,0) in the S8 = -1, Rev = -1? Wait: earlier task-50 printed:
# Cone (0, 0): theta (Rev=-1, S8=-1), w (Rev=-1, S8=-1)!!
# WHY DID BOTH w AND theta AT (0,0) HAVE Rev=-1 AND S8=-1?!
# Let's check the OTHER cones of theta! At (pi,0): Rev=+1, S8=-1! At (pi/2, pi/2): Rev~0, S8=-1!
# Wait: WHERE is the Rev=+1, S8=-1 "light band" of CRY-820?!
# In CRY-820, at k=(0,0,0), the light band is -e^{+-i th}, which is at E = pi!
# Let's check the E = pi cones at (0,0), (pi,0), (pi/2,pi/2) too!
print("\nChecking E = pi cones at (0,0) and (pi,0):")
for label, px0, py0 in [("(0,0)", 0.0, 0.0), ("(pi,0)", np.pi, 0.0), ("(pi/2,pi/2)", np.pi/2, np.pi/2)]:
    r = 0.02
    phi = 0.23
    V = V_k0(px0 + r * np.cos(phi), py0 + r * np.sin(phi))
    ev, vecs = np.linalg.eig(V)
    ang = np.angle(ev)
    # near pi:
    off_pi = np.angle(-ev)
    idx = np.where((np.abs(off_pi) > 0.1 * r) & (np.abs(off_pi) < 2.5 * r))[0]
    info = []
    for i in sorted(idx, key=lambda j: off_pi[j]):
        v = vecs[:, i]
        info.append({
            'off_pi': round(float(off_pi[i]), 7),
            'Rev': round(float(np.real(v.conj() @ Rev @ v)), 4),
            'S8': round(float(np.real(v.conj() @ S8 @ v)), 4),
        })
    print(f"  Near E=pi at {label}: {info}")
