"""Analyze the exact origin of:
  1. the half-integer ladder sqrt(2*beta*(n + 1/2)) (multiplicity 6)
  2. the integer ladder sqrt(2*beta*n) (multiplicity 4)
  3. the split zero mode +-E0 ~= +-beta/2 (multiplicity 2+2)
  4. whether the CRY-820 light band (S8 = -1, Rev = +1) carries the half-integer ladder.
Does NOT import anything from sims/run1791/.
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
Pi_plus = [0.5 * (I4 - 1j * La) for La in L_mats]
Pi_minus = [0.5 * (I4 + 1j * La) for La in L_mats]
S8 = np.full((8, 8), 0.25) - np.eye(8)
Rev = np.kron(np.array([[0, 1], [1, 0]], dtype=float), np.eye(4))

def V_k0(px, py):
    """V*(2*px, 2*py, 0) where px = kx/2, py = ky/2 in [-pi, pi)."""
    Fx = np.cos(px) * I4 - np.sin(px) * Li
    Fy = np.cos(py) * I4 - np.sin(py) * Lj
    A = Fy @ Fx
    B = Fx @ Fy
    D = np.zeros((8, 8), dtype=complex)
    D[:4, :4] = A
    D[4:, 4:] = B
    return Rev @ D @ S8

print("=" * 70)
print("1. Zero-field Dirac cones of V*(2*px, 2*py, 0) in [-pi, pi)^2 near E = 0")
print("=" * 70)

# List all candidate points where w=0 or th=0:
# w = 0: cos(px)*cos(py) = 1 => (0,0), (-pi,-pi) [equiv to (pi,pi)]
# th = 0: cos(2*px)*cos(2*py) = 1 => {0, -pi}^2 (4 pts) and {pi/2, -pi/2}^2 (4 pts)
cones = [
    ('(0, 0)', 0.0, 0.0),
    ('(pi, pi)', np.pi, np.pi),
    ('(pi, 0)', np.pi, 0.0),
    ('(0, pi)', 0.0, np.pi),
    ('(pi/2, pi/2)', np.pi/2, np.pi/2),
    ('(-pi/2, pi/2)', -np.pi/2, np.pi/2),
    ('(pi/2, -pi/2)', np.pi/2, -np.pi/2),
    ('(-pi/2, -pi/2)', -np.pi/2, -np.pi/2),
]

def berry_phase_around_cone(px0, py0, radius=0.02, n_pts=120, E_target_sign=1):
    """Compute Berry phase of each near-zero band around a small circle around (px0, py0)."""
    # First check how many eigenvalues are near 0 at radius along +x
    V_ref = V_k0(px0 + radius, py0)
    ev, vecs = np.linalg.eig(V_ref)
    ang = np.angle(ev)
    # Find modes with 0.2*radius < |ang| < 3*radius
    idx = np.where((np.abs(ang) > 0.1 * radius) & (np.abs(ang) < 2.5 * radius))[0]
    # Sort by angle
    idx = idx[np.argsort(ang[idx])]
    # Track positive-energy modes (ang > 0) around the circle
    pos_idx = [i for i in idx if ang[i] > 0]
    # Note: at (0,0) and (pi,pi), w and th are DEGENERATE on axes! Perturb slightly or track subspace!
    # Actually at generic angle phi, w(r cos phi, r sin phi) != th(r cos phi, r sin phi) except when |cos phi|==|sin phi| or axes!
    # Wait: let's check at phi_0 = 0.23 rad!
    phi0 = 0.23
    thetas = np.linspace(phi0, phi0 + 2 * np.pi, n_pts + 1)
    # Track subspaces of nearly degenerate bands? Or track individual non-degenerate bands at phi0
    V0 = V_k0(px0 + radius * np.cos(phi0), py0 + radius * np.sin(phi0))
    ev0, vec0 = np.linalg.eig(V0)
    ang0 = np.angle(ev0)
    pos0 = sorted([i for i in range(8) if 0.1 * radius < ang0[i] < 2.5 * radius], key=lambda i: ang0[i])
    results_cone = []
    for k_mode in pos0:
        v_start = vec0[:, k_mode]
        v_prev = v_start.copy()
        prod = 1.0 + 0.0j
        # Also record Rev and S8 expectation values on v_start
        rev_exp = float(np.real(v_start.conj() @ Rev @ v_start))
        s8_exp = float(np.real(v_start.conj() @ S8 @ v_start))
        for m in range(1, n_pts + 1):
            th_m = thetas[m]
            Vm = V_k0(px0 + radius * np.cos(th_m), py0 + radius * np.sin(th_m))
            evm, vecm = np.linalg.eig(Vm)
            # Match closest eigenvector in overlap
            ov = np.abs(vec0[:, k_mode].conj() @ vecm) if m == 0 else np.abs(v_prev.conj() @ vecm)
            best = int(np.argmax(ov))
            v_cur = vecm[:, best]
            prod *= (v_prev.conj() @ v_cur)
            v_prev = v_cur
        # Close loop overlap
        # Wait: phase of v_cur relative to v_start is v_prev.conj() @ v_start (already in prod if we replace last step with v_start!)
        # Actually prod = <v_0|v_1><v_1|v_2>...<v_{N-1}|v_N>, and since v_N and v_0 are same eigenstate up to phase,
        # <v_N|v_0> closes the gauge-invariant Wilson loop!
        prod *= (v_prev.conj() @ v_start)
        berry = np.angle(prod)
        # Identify dispersion at phi0: w or theta
        px_t = px0 + radius * np.cos(phi0)
        py_t = py0 + radius * np.sin(phi0)
        w_val = np.arccos(np.cos(px_t) * np.cos(py_t))
        th_val = 0.5 * np.arccos(np.cos(2 * px_t) * np.cos(2 * py_t))
        band_name = 'w' if abs(ang0[k_mode] - w_val) < abs(ang0[k_mode] - th_val) else 'theta'
        results_cone.append({
            'band': band_name,
            'E_at_r': float(ang0[k_mode]),
            'berry_over_pi': float(berry / np.pi),
            'Rev': round(rev_exp, 4),
            'S8': round(s8_exp, 4),
        })
    return results_cone

cone_info = {}
for name, px0, py0 in cones:
    info = berry_phase_around_cone(px0, py0)
    print(f"  Cone {name:15s}: {info}")
    cone_info[name] = info

print("\n" + "=" * 70)
print("2. Effective 2x2 / subspace structure & Landau eigenstate projection")
print("=" * 70)

# Build U_mag(Qp, beta, Kx=0, ky=0) and project eigenstates onto zero-field bands and cone regions!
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

Qp = 240
beta = 2 * np.pi / Qp
U, S_full, Rev_full = build_U_mag(Qp, beta, Kx=0.0, ky=0.0)
evals, evecs = np.linalg.eig(U)
ang = np.angle(evals)

# Inspect eigenstates with 0 < ang < 0.25 (covers E0 ~ 0.013, n=0+1/2 ~ 0.160, n=1 ~ 0.228)
sel = np.where((ang > 1e-6) & (ang < 0.25))[0]
sel = sel[np.argsort(ang[sel])]

# For each state, compute:
# - energy E, E^2/(2*beta)
# - <S8>, <Rev>
# - distribution over kinetic momentum (px, py_kin):
#   FT along X gives psi(px, X) wait: in Landau-y gauge, X is the guiding center for py_kin = -beta * X (since ky=0)!
#   Wait: if we instead look at local X distribution (which gives py_kin = (-beta*X) mod 2pi in [-pi, pi)!)
#   AND FT in X gives px in [-pi, pi)!
#   Wait: even better, compute the Wigner / Husimi-like joint weight in (px, py_kin = -beta*X):
#   Wait: X and px don't commute, so check marginal weights in px AND marginal weights in py_kin = -beta*X separately,
#   PLUS local projection onto V_k0(px, py) by evaluating <psi | V_mag_proj>? Wait: marginal weights in px and py_kin tell us immediately!
#   Let's check: the cones sit at:
#   - (0, 0): px ~ 0, py ~ 0
#   - (pi, pi): px ~ +-pi, py ~ +-pi
#   - (pi, 0): px ~ +-pi, py ~ 0
#   - (0, pi): px ~ 0, py ~ +-pi
#   - (+-pi/2, +-pi/2): px ~ +-pi/2, py ~ +-pi/2
#   Notice! In Landau-y gauge (ky=0), py_kin = (-beta * X) mod 2pi!
#   Wait: py_kin = 0 corresponds to X ~ 0 (or Qp); py_kin = pi corresponds to X ~ Qp/2; py_kin = +-pi/2 corresponds to X ~ Qp/4, 3*Qp/4!
#   And px corresponds to FFT frequency of psi(X)!
#   Since the cone width is sqrt(beta) ~ 0.16 rad << pi/2, the eigenstates at X ~ 0, Qp/4, Qp/2, 3Qp/4 are COMPLETELY DISJOINT in X!

print(f"\nEigenstate anatomy for Qp={Qp} (beta={beta:.6f}):")
print("  Note: py_kin = -beta*X: X~0 => py~0; X~60 => py~-pi/2; X~120 => py~pi; X~180 => py~+pi/2")
print("  Note: px from FFT(X): px~0, +-pi/2, pi")

def localize_weight_X(v8):
    # v8 has shape (8*Qp,): fwd (4*Qp), back (4*Qp)
    vf = v8[:4 * Qp].reshape(Qp, 4)
    vb = v8[4 * Qp:].reshape(Qp, 4)
    wX = np.sum(np.abs(vf)**2 + np.abs(vb)**2, axis=1)
    # Weight near py_kin = 0 (X near 0), pi (X near Qp/2), +-pi/2 (X near Qp/4 or 3Qp/4)
    d0 = np.minimum(np.arange(Qp), Qp - np.arange(Qp))
    dpi = np.abs(np.arange(Qp) - Qp // 2)
    dhalf = np.minimum(np.abs(np.arange(Qp) - Qp // 4), np.abs(np.arange(Qp) - 3 * Qp // 4))
    r = Qp // 10
    w_py0 = float(wX[d0 <= r].sum())
    w_pypi = float(wX[dpi <= r].sum())
    w_pyhalf = float(wX[dhalf <= r].sum())
    # FFT in X -> px
    fftf = np.fft.fft(vf, axis=0) / np.sqrt(Qp)
    fftb = np.fft.fft(vb, axis=0) / np.sqrt(Qp)
    wpx = np.sum(np.abs(fftf)**2 + np.abs(fftb)**2, axis=1)
    w_px0 = float(wpx[d0 <= r].sum())
    w_pxpi = float(wpx[dpi <= r].sum())
    w_pxhalf = float(wpx[dhalf <= r].sum())
    return (w_py0, w_pypi, w_pyhalf), (w_px0, w_pxpi, w_pxhalf)

# Also check band projection using local (px, py_kin) or compare V* eigenstates at (0,0) etc.
state_records = []
for idx in sel:
    v = evecs[:, idx]
    v = v / np.linalg.norm(v)
    E = float(ang[idx])
    s8v = float(np.real(v.conj() @ S_full @ v))
    revv = float(np.real(v.conj() @ Rev_full @ v))
    (wy0, wypi, wyh), (wx0, wxpi, wxh) = localize_weight_X(v)
    rec = {
        'E': round(E, 7),
        'E2_over_2beta': round(E**2 / (2 * beta), 5),
        'E_over_beta': round(E / beta, 5),
        'S8': round(s8v, 4),
        'Rev': round(revv, 4),
        'py_(0,pi,pi/2)': [round(wy0, 3), round(wypi, 3), round(wyh, 3)],
        'px_(0,pi,pi/2)': [round(wx0, 3), round(wxpi, 3), round(wxh, 3)],
    }
    state_records.append(rec)
    print(f"  E={E:.7f} (E/b={E/beta:6.3f}, E^2/2b={E**2/(2*beta):6.4f}) | S8={s8v:+.3f}, Rev={revv:+.3f} | py(0,pi,pi/2)=({wy0:.2f},{wypi:.2f},{wyh:.2f}) | px(0,pi,pi/2)=({wx0:.2f},{wxpi:.2f},{wxh:.2f})")

with open('<local-path>', 'w') as f:
    json.dump({'cones': cone_info, 'states_Qp240': state_records}, f, indent=2)
print("\nSaved verify_d_origin.json")
