"""Independent verification of CRY-859 part (d):
Test gauge invariance (Landau-y, Landau-x, symmetric gauge) and lattice-size independence
of the half-integer ladder and split zeroth Landau level on V*.
Does NOT import anything from sims/run1791/.
"""
import json
import numpy as np

# 4x4 quaternion left-multiplication matrices on (q0, q1, q2, q3)
# q_left = i, j, k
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

# Verify quaternion algebra
assert np.allclose(Li @ Li, -np.eye(4))
assert np.allclose(Lj @ Lj, -np.eye(4))
assert np.allclose(Lk @ Lk, -np.eye(4))
assert np.allclose(Li @ Lj, Lk)

def make_gauge_links(L, beta, gauge):
    """Return ax[X, Y], ay[X, Y] link phases on an L x L periodic torus with flux beta per plaquette."""
    ax = np.zeros((L, L), dtype=float)
    ay = np.zeros((L, L), dtype=float)
    if gauge == 'landau_y':
        for X in range(L):
            ay[X, :] = beta * X
    elif gauge == 'landau_x':
        for Y in range(L):
            ax[:, Y] = -beta * Y
    elif gauge == 'symmetric':
        for X in range(L):
            for Y in range(L):
                ax[X, Y] = -0.5 * beta * (L + 1) * Y if X == L - 1 else -0.5 * beta * Y
                ay[X, Y] =  0.5 * beta * (L + 1) * X if Y == L - 1 else  0.5 * beta * X
    else:
        raise ValueError(f"Unknown gauge {gauge}")
    # Verify every plaquette has exact flux beta mod 2*pi
    for X in range(L):
        for Y in range(L):
            phi_p = ax[X, Y] + ay[(X + 1) % L, Y] - ax[X, (Y + 1) % L] - ay[X, Y]
            err = abs(np.exp(1j * phi_p) - np.exp(1j * beta))
            assert err < 1e-12, f"Plaquette ({X},{Y}) flux mismatch in {gauge}: {err}"
    return ax, ay

def build_Vstar_torus(L, ax, ay):
    """Build 8*L^2 x 8*L^2 unitary walk V* = Rev diag(Fy Fx, Fx Fy) S8 on L x L torus."""
    N = L * L
    Fx = np.zeros((4 * N, 4 * N), dtype=complex)
    Fy = np.zeros((4 * N, 4 * N), dtype=complex)
    for X in range(L):
        for Y in range(L):
            dst = X * L + Y
            # x-direction: Pi_+ moves (X-1, Y) -> (X, Y) with e^{i ax[X-1, Y]}
            #              Pi_- moves (X+1, Y) -> (X, Y) with e^{-i ax[X, Y]}
            Xm = (X - 1) % L
            Xp = (X + 1) % L
            src_xm = Xm * L + Y
            src_xp = Xp * L + Y
            Fx[4 * dst:4 * dst + 4, 4 * src_xm:4 * src_xm + 4] += Pi_plus[0] * np.exp(1j * ax[Xm, Y])
            Fx[4 * dst:4 * dst + 4, 4 * src_xp:4 * src_xp + 4] += Pi_minus[0] * np.exp(-1j * ax[X, Y])
            # y-direction: Pi_+ moves (X, Y-1) -> (X, Y) with e^{i ay[X, Y-1]}
            #              Pi_- moves (X, Y+1) -> (X, Y) with e^{-i ay[X, Y]}
            Ym = (Y - 1) % L
            Yp = (Y + 1) % L
            src_ym = X * L + Ym
            src_yp = X * L + Yp
            Fy[4 * dst:4 * dst + 4, 4 * src_ym:4 * src_ym + 4] += Pi_plus[1] * np.exp(1j * ay[X, Ym])
            Fy[4 * dst:4 * dst + 4, 4 * src_yp:4 * src_yp + 4] += Pi_minus[1] * np.exp(-1j * ay[X, Y])
    # k_z = 0 => Fz = I
    A = Fy @ Fx
    B = Fx @ Fy
    # Build U in site-interleaved or [fwd(4N), back(4N)] basis:
    # Let's use [fwd(4N), back(4N)] basis
    S_full = np.zeros((8 * N, 8 * N), dtype=complex)
    for idx_site in range(N):
        sl_f = slice(4 * idx_site, 4 * idx_site + 4)
        sl_b = slice(4 * N + 4 * idx_site, 4 * N + 4 * idx_site + 4)
        S_full[sl_f, sl_f] = S8[:4, :4]
        S_full[sl_f, sl_b] = S8[:4, 4:]
        S_full[sl_b, sl_f] = S8[4:, :4]
        S_full[sl_b, sl_b] = S8[4:, 4:]
    D = np.zeros((8 * N, 8 * N), dtype=complex)
    D[:4 * N, :4 * N] = A
    D[4 * N:, 4 * N:] = B
    Rev = np.zeros((8 * N, 8 * N), dtype=complex)
    Rev[:4 * N, 4 * N:] = np.eye(4 * N)
    Rev[4 * N:, :4 * N] = np.eye(4 * N)
    U = Rev @ D @ S_full
    return U

def build_Vstar_bloch(Lx, beta, Kx=0.0, ky=0.0, gauge='landau_y'):
    """1D strip of length Lx (must satisfy beta*Lx = 2*pi*m) with Bloch momenta (Kx, ky)."""
    # Note: if gauge == 'landau_y', ay = beta * X
    N = Lx
    Fx = np.zeros((4 * N, 4 * N), dtype=complex)
    Fy = np.zeros((4 * N, 4 * N), dtype=complex)
    for X in range(Lx):
        Xm = (X - 1) % Lx
        Xp = (X + 1) % Lx
        ph_m = np.exp(-1j * Kx) if X == 0 else 1.0
        ph_p = np.exp(1j * Kx) if X == Lx - 1 else 1.0
        Fx[4 * X:4 * X + 4, 4 * Xm:4 * Xm + 4] += Pi_plus[0] * ph_m
        Fx[4 * X:4 * X + 4, 4 * Xp:4 * Xp + 4] += Pi_minus[0] * ph_p
        e_y = np.exp(1j * beta * X)
        Fy[4 * X:4 * X + 4, 4 * X:4 * X + 4] += Pi_plus[1] * e_y * np.exp(-1j * ky) + Pi_minus[1] * np.conj(e_y) * np.exp(1j * ky)
    A = Fy @ Fx
    B = Fx @ Fy
    S_full = np.zeros((8 * N, 8 * N), dtype=complex)
    for X in range(Lx):
        sl_f = slice(4 * X, 4 * X + 4)
        sl_b = slice(4 * N + 4 * X, 4 * N + 4 * X + 4)
        S_full[sl_f, sl_f] = S8[:4, :4]
        S_full[sl_f, sl_b] = S8[:4, 4:]
        S_full[sl_b, sl_f] = S8[4:, :4]
        S_full[sl_b, sl_b] = S8[4:, 4:]
    D = np.zeros((8 * N, 8 * N), dtype=complex)
    D[:4 * N, :4 * N] = A
    D[4 * N:, 4 * N:] = B
    Rev = np.zeros((8 * N, 8 * N), dtype=complex)
    Rev[:4 * N, 4 * N:] = np.eye(4 * N)
    Rev[4 * N:, :4 * N] = np.eye(4 * N)
    return Rev @ D @ S_full

def cluster_levels(angles, tol=1e-5):
    vals = np.sort(angles)
    cl = []
    for v in vals:
        if cl and abs(v - cl[-1][-1]) < tol:
            cl[-1].append(v)
        else:
            cl.append([v])
    return [(float(np.mean(c)), len(c)) for c in cl]

out = {'gauge_tests': {}, 'size_tests': {}, 'bloch_supercell_tests': {}}

print("=" * 70)
print("TEST 1: Gauge invariance on full 2D periodic L x L torus")
print("=" * 70)
for L, Qp in [(12, 12), (16, 16), (18, 9), (18, 18)]:
    beta = 2 * np.pi / Qp
    spectra = {}
    for g in ('landau_y', 'landau_x', 'symmetric'):
        ax, ay = make_gauge_links(L, beta, g)
        U = build_Vstar_torus(L, ax, ay)
        unit_err = np.max(np.abs(U @ U.conj().T - np.eye(len(U))))
        ev = np.linalg.eigvals(U)
        ang = np.sort(np.angle(ev))
        spectra[g] = ang
        if g == 'landau_y':
            unit_y = unit_err
    # Compare eigenvalues directly via exp(i * ang) sorted by angle (or Hungarian / nearest match)
    # Since eigenvalues are on unit circle, check max difference of sorted exp(i*ang)
    # Wait: wrap around -pi/+pi can happen for eigenvalues near pi; compare sorted (real, imag) or angle mod 2pi shifted
    def spec_diff(a, b):
        za = np.exp(1j * a)
        zb = np.exp(1j * b)
        # sort by (round(angle % 2pi, 10))
        aa = np.sort(np.mod(a + 1e-7, 2 * np.pi))
        bb = np.sort(np.mod(b + 1e-7, 2 * np.pi))
        return float(np.max(np.abs(np.exp(1j * aa) - np.exp(1j * bb))))

    d_yx = spec_diff(spectra['landau_y'], spectra['landau_x'])
    d_ys = spec_diff(spectra['landau_y'], spectra['symmetric'])
    pos_small = spectra['landau_y'][(spectra['landau_y'] > 1e-6) & (spectra['landau_y'] < 0.7)]
    cl = cluster_levels(pos_small, tol=1e-4)
    print(f"L={L}, Qp={Qp}, beta={beta:.6f}: max|spec(Ly)-spec(Lx)|={d_yx:.3e}, max|spec(Ly)-spec(Sym)|={d_ys:.3e}")
    print(f"  low positive levels (E, mult): {[(round(e, 7), m) for e, m in cl[:6]]}")
    print(f"  E0 / beta = {cl[0][0] / beta:.6f}, E_half^2 / (2*beta) = {cl[1][0]**2 / (2*beta):.6f}")
    out['gauge_tests'][f'L{L}_Qp{Qp}'] = {
        'beta': beta,
        'diff_landau_y_vs_x': d_yx,
        'diff_landau_y_vs_sym': d_ys,
        'low_levels': [(round(e, 8), m) for e, m in cl[:8]],
    }

print("\n" + "=" * 70)
print("TEST 2: Lattice size independence at fixed beta (2D torus & 1D Bloch supercell)")
print("=" * 70)
# Compare L=9 vs L=18 at fixed Qp=9 (beta = 2pi/9) on full 2D torus
# Also add L=9, Qp=9 quick torus check:
ax9, ay9 = make_gauge_links(9, 2 * np.pi / 9, 'landau_y')
U9 = build_Vstar_torus(9, ax9, ay9)
ang9 = np.angle(np.linalg.eigvals(U9))
s9 = cluster_levels(ang9[(ang9 > 1e-6) & (ang9 < 0.7)], tol=1e-4)
s18 = out['gauge_tests']['L18_Qp9']['low_levels']
print("2D Torus Qp=9 (beta=2pi/9): L=9 levels:", s9[:5])
print("2D Torus Qp=9 (beta=2pi/9): L=18 levels:", s18[:5])
for (e1, m1), (e2, m2) in zip(s9[:5], s18[:5]):
    print(f"  |E(L=18) - E(L=9)| = {abs(e2 - e1):.3e}, mult ratio = {m2/m1:.1f}")
out['size_tests']['L9_vs_L18_Qp9'] = {'L9': s9[:6], 'L18': s18[:6]}

# 1D Bloch supercells: fixed Qp = 60, 120, 240, test Lx = Qp vs Lx = 2*Qp vs Lx = 3*Qp!
for Qp in (60, 120, 240):
    beta = 2 * np.pi / Qp
    base_cl = None
    out['bloch_supercell_tests'][str(Qp)] = {}
    for mult in (1, 2, 3):
        Lx = mult * Qp
        U = build_Vstar_bloch(Lx, beta, Kx=0.13, ky=0.27)
        ang = np.angle(np.linalg.eigvals(U))
        pos = ang[(ang > 1e-7) & (ang < 0.5)]
        cl = cluster_levels(pos, tol=1e-5)
        print(f"  Bloch Qp={Qp}, Lx={Lx}: first 5 levels = {[(round(e, 7), m) for e, m in cl[:5]]}")
        out['bloch_supercell_tests'][str(Qp)][f'Lx_{Lx}'] = [(round(e, 8), m) for e, m in cl[:8]]
        if base_cl is None:
            base_cl = cl
        else:
            diffs = [abs(cl[i][0] - base_cl[i][0]) for i in range(min(5, len(cl), len(base_cl)))]
            ratios = [cl[i][1] / base_cl[i][1] for i in range(min(5, len(cl), len(base_cl)))]
            print(f"    max |E(Lx={Lx}) - E(Lx={Qp})| = {max(diffs):.3e}, mult ratios = {ratios}")

print("\n" + "=" * 70)
print("TEST 3: Small-beta scaling of E0 / beta and half-integer levels")
print("=" * 70)
scaling = {}
for Qp in (60, 120, 240, 360, 480):
    beta = 2 * np.pi / Qp
    U = build_Vstar_bloch(Qp, beta, Kx=0.0, ky=0.0)
    ang = np.angle(np.linalg.eigvals(U))
    pos = np.sort(ang[(ang > 1e-8) & (ang < 0.35)])
    cl = cluster_levels(pos, tol=1e-5)
    e0, m0 = cl[0]
    print(f"  Qp={Qp:3d}, beta={beta:.7f}: E0={e0:.8f} (mult {m0}), E0/beta={e0/beta:.7f}, (0.5 - E0/beta)/beta={(0.5 - e0/beta)/beta:.4f}")
    scaling[str(Qp)] = {'beta': beta, 'E0': e0, 'E0_over_beta': e0 / beta, 'cl': cl[:10]}
out['scaling'] = scaling

with open('<local-path>', 'w') as f:
    json.dump(out, f, indent=2)
print("\nSaved verify_d_landau.json")
