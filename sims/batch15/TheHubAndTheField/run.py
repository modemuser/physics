#!/usr/bin/env python3
"""B7 TheHubAndTheField: theta_j as link potential vs momentum, lattice gauge covariance &
Landau levels vs spine/charged-body.md, and colour-blindness from 3-colour closing roots."""
import sys, json, collections, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
import sympy as sp
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))

S8, Rev, X16 = LB.S8.real.astype(float), LB.Rev.real.astype(float), lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Wlag(k, m):
    UL = Uh(k, Lq)
    UR = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR]])
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ U16

# ==============================================================================
# (a) theta_j as link potential on a 2D (or 3D) lattice: minimal coupling,
# gauge invariance, Landau levels, and continuum Dirac Hamiltonian
# ==============================================================================
say("=== (a) Link potential minimal coupling, gauge covariance & Landau levels ===")
# Notice how Uh(k, G) is built: F(a, k[a], G) = cos(k[a]/2) I - sin(k[a]/2) G[a]!
# In Fourier space, cos(k[a]/2) I - sin(k[a]/2) G[a] = 1/2 (I + i G[a]) e^{i k[a]/2} + 1/2 (I - i G[a]) e^{-i k[a]/2},
# which is a half-step shift (or Peierls link phase e^{+-i g a_j(x)/2} per half-hop, i.e., e^{+-i g a_j(x)} per whole cell step)!
# Let's build the EXACT position-space minimal-coupling operator on a finite periodic L_x x L_y square lattice (two hops x, y)
# with Peierls phase a_j(x) in Landau gauge A_x(x,y) = -B * y, A_y(x,y) = 0 (flux beta = B per plaquette):
def build_lattice_walk_2d(Lx, Ly, g, m, beta):
    """Build exact 16 * Lx * Ly lattice unitary for Wlag in x-y plane with uniform magnetic flux beta (A_x = -beta*y)."""
    N_sites = Lx * Ly
    def idx(x, y): return (x % Lx) * Ly + (y % Ly)
    # Minimal Peierls rule on half-steps along axis mu:
    # Check translation U_mu: shift(mu) maps |x> -> c^+ |x+mu> + c^- |x-mu> with link phase!
    # Wait: F_mu(k) = cos(k_mu/2) I - sin(k_mu/2) G_mu: in position space on integer sites where hop length = 1/2?
    # Or use k_mu = p_mu + g * A_mu(x), symmetric Peierls splitting across P^+ and P^-!
    # Check exact unitary Peierls hop along axis a (shift by +-1 site per full step, so e^{+-i p_a} = P_a^{+-1},
    # i.e. 2*x coordinate or half-step: F_a = 1/2(I + i G_a) T_{+a/2} + 1/2(I - i G_a) T_{-a/2}).
    # On integer sites for lattice spacing 1/2 (i.e. full link = 2 half-steps, A = link phase per unit cell, so phase per half-step = g*A/2):
    # Wait: even cleaner, F_a(p + g a) has shift operator T_a(x) |x, y> = exp(+i g a_a(x)/2) |x + e_a, y> for +1,
    # Wait: if B_mu^+ = 1/2 (I + i G_mu) and B_mu^- = 1/2 (I - i G_mu) are orthogonal projectors (since (i G_mu)^2 = -G_mu^2 = +I!):
    # Then U_step(mu, A_mu) = sum_x [ e^{+i g A_mu(x)} B_mu^+ |x+mu><x| + e^{-i g A_mu(x-mu)} B_mu^- |x-mu><x| ] is EXACTLY UNITARY for ANY link field A_mu(x)!
    def hop_mat_16(axis, A_field, sign_k=1):
        # Returns (16*N_sites) x (16*N_sites) unitary for one axis hop F_axis
        # For L and R blocks: note UR_lag = S8 @ Uh(k, R) @ S8 uses +k as well!
        # Inside Uh = Rev blk(A, B) S8:
        # In A_ (top 4x4 of L and R), F_a(k) has cos(k/2) - sin(k/2) G_a; in B_ (bottom 4x4), B_ uses the SAME k (just reversed order)!
        # Let's use 8x8 projector decomposition for each G_a in L and R:
        # Note (i L_a)^2 = I_4, so P_L^+ = (I + i L_a)/2, P_L^- = (I - i L_a)/2, and
        # cos(k/2) I - sin(k/2) L_a = e^{+i k/2} P_L^+ + e^{-i k/2} P_L^-! (CHECK SIGN: (cos + i sin)(I+iL)/2 + (cos - i sin)(I-iL)/2 = cos I - sin L! EXACT!)
        # Scaling lattice constant so k/2 = p_a + g A_a (1 lattice unit per half-hop, so unit plaquette = 1 step x 1 step -> phase g * beta per unit step!):
        def block_4(G_mat):
            Pp = 0.5 * (np.eye(4) + 1j * G_mat)
            Pm = 0.5 * (np.eye(4) - 1j * G_mat)
            M = np.zeros((4 * N_sites, 4 * N_sites), dtype=complex)
            dx, dy = (1, 0) if axis == 0 else (0, 1)
            for x in range(Lx):
                for y in range(Ly):
                    i0 = idx(x, y)
                    ip = idx(x + dx, y + dy)
                    im = idx(x - dx, y - dy)
                    ph_p = np.exp(1j * sign_k * g * A_field(x, y))
                    ph_m = np.exp(-1j * sign_k * g * A_field(x - dx, y - dy))
                    M[4*ip:4*(ip+1), 4*i0:4*(i0+1)] += ph_p * Pp
                    M[4*im:4*(im+1), 4*i0:4*(i0+1)] += ph_m * Pm
            return M
        AL = block_4(Lq[axis]); BL = AL.copy()
        AR = block_4(Rq[axis]); BR = AR.copy()
        # Note: in full 16*N_sites ordering (site outer or wire outer): let's make site outer, wire inner -> or easier: kron!
        # Let's build U_pos^+ and U_pos^- directly (N_sites x N_sites):
        Tp = np.zeros((N_sites, N_sites), dtype=complex)
        dx, dy = (1, 0) if axis == 0 else (0, 1)
        for x in range(Lx):
            for y in range(Ly):
                Tp[idx(x + dx, y + dy), idx(x, y)] = np.exp(1j * sign_k * g * A_field(x, y))
        Tm = Tp.conj().T # exact adjoint so Tp^+ Pp + Tm^- Pm is strictly UNITARY!
        # Verify F_a on single wire block:
        def f16(G_L, G_R):
            PLp = 0.5*(np.eye(4)+1j*G_L); PLm = 0.5*(np.eye(4)-1j*G_L)
            PRp = 0.5*(np.eye(4)+1j*G_R); PRm = 0.5*(np.eye(4)-1j*G_R)
            F_Lp = np.kron(np.eye(2), PLp); F_Lm = np.kron(np.eye(2), PLm)
            F_Rp = np.kron(np.eye(2), PRp); F_Rm = np.kron(np.eye(2), PRm)
            M16_p = np.block([[F_Lp, np.zeros((8,8))], [np.zeros((8,8)), F_Rp]])
            M16_m = np.block([[F_Lm, np.zeros((8,8))], [np.zeros((8,8)), F_Rm]])
            return np.kron(Tp, M16_p) + np.kron(Tm, M16_m)
        # Note in Wlag, A_ = F_1 F_0 and B_ = F_0 F_1 in 2D! Wait: let's assemble A_ and B_ cleanly using Tp, Tm for F_0 and F_1!
        return Tp, Tm

    # Landau gauge on torus: A_x(x, y) = -beta * y, A_y(x, y) = 0, EXCEPT boundary strip for periodic wrap if needed!
    # For quantized flux g * beta = 2 * pi * p / Ly, with A_x(x, y) = -beta * y, A_y(x, Ly-1) = 0? No: on wrap y=Ly-1 -> y=0, A_x(x, Ly) = -beta*Ly vs 0;
    # If g * beta * Ly = 2 * pi * integer (e.g. g=1, beta = 2*pi / Ly), A_x mod 2pi wraps cleanly! Wait: for x=Lx-1 -> 0, A_y=0 needs no twist!
    # Wait: plaquette around (x, y) -> (x+1, y) -> (x+1, y+1) -> (x, y+1) -> (x, y):
    # Phi = A_x(x, y) + A_y(x+1, y) - A_x(x, y+1) - A_y(x, y) = -beta*y - (-beta*(y+1)) = +beta (and for y=Ly-1 -> 0: -beta*(Ly-1) - 0 = -(Ly-1)*beta == +beta mod 2pi/g when g*beta*Ly = 2pi)!
    Ax = lambda x, y: -beta * y
    Ay = lambda x, y: 0.0
    T0p, T0m = hop_mat_16(0, Ax)
    T1p, T1m = hop_mat_16(1, Ay)
    def make_F(Tp, Tm, axis, block='L'):
        G = Lq if block == 'L' else Rq
        Pp = 0.5 * (np.eye(4) + 1j * G[axis])
        Pm = 0.5 * (np.eye(4) - 1j * G[axis])
        return np.kron(Tp, Pp) + np.kron(Tm, Pm)
    AL = make_F(T1p, T1m, 1, 'L') @ make_F(T0p, T0m, 0, 'L')
    BL = make_F(T0p, T0m, 0, 'L') @ make_F(T1p, T1m, 1, 'L')
    AR = make_F(T1p, T1m, 1, 'R') @ make_F(T0p, T0m, 0, 'R')
    BR = make_F(T0p, T0m, 0, 'R') @ make_F(T1p, T1m, 1, 'R')
    # Assemble 16*N_sites cleanly with site index FIRST: reshape blocks of 4*N_sites
    I_N = np.eye(N_sites, dtype=complex)
    def conj_site(M4N, op8):
        # Apply op8 across the two 4-blocks inside 8*N_sites
        return np.kron(I_N, op8) @ M4N @ np.kron(I_N, op8)
    # Wait: easier if wire index is OUTER (16 blocks of N_sites)! Then U_wire acts via kron(op16, I_N)!
    # Above we wrote kron(Tp, Pp) = site OUTER, wire INNER! So kron(I_N, S8) wraps cleanly!
    # Reorder (8*N_sites): A and B blocks sit as top/bottom 4 inside 8, so to put site outer and 8-wire inner:
    # Let's map (block 2, site N, wire 4) -> (site N, block 2, wire 4)!
    P_perm = np.zeros((8 * N_sites, 8 * N_sites), dtype=float)
    for b in range(2):
        for s in range(N_sites):
            for w in range(4):
                P_perm[8*s + 4*b + w, 4*N_sites*b + 4*s + w] = 1.0
    L8 = np.kron(I_N, Rev) @ P_perm @ np.block([[AL, np.zeros((4*N_sites, 4*N_sites))], [np.zeros((4*N_sites, 4*N_sites)), BL]]) @ P_perm.T @ np.kron(I_N, S8)
    R8 = np.kron(I_N, S8 @ Rev) @ P_perm @ np.block([[AR, np.zeros((4*N_sites, 4*N_sites))], [np.zeros((4*N_sites, 4*N_sites)), BR]]) @ P_perm.T # wait S8 on both sides: S8 (Rev blk S8) S8 = S8 Rev blk!
    U16_lat = np.block([[L8, np.zeros((8*N_sites, 8*N_sites))], [np.zeros((8*N_sites, 8*N_sites)), R8]])
    M16_lat = np.kron(np.eye(2), np.eye(8*N_sites)) # apply M(m) in site-outer? Wait U16_lat has L/R outer, site middle, 8-wire inner!
    # Put L/R outer in M(m) too! X16 in (2, 8) -> swap kron(I_N, X) vs X16! Let's check X16 structure!
    return U16_lat

# Quick check of X16 structure and continuum Dirac expansion at q -> 0!
say("  Checking X16 block structure:", np.max(np.abs(X16[:8,:8])), np.max(np.abs(X16[8:,8:])), "X16[:8,8:]==S8?", np.allclose(X16[:8,8:], S8), "I8?", np.allclose(X16[:8,8:], np.eye(8)))
print("  X16[:8, 8:] nonzero cols:", np.nonzero(X16[:8, 8:]))

# Continuum first-order expansion of Wlag(k, m) in k = q + g * A on the spin-1/2 Dirac sector:
# Note from lib1659: inside the U16(0) = +1 eigenspace (8D), the spin-1/2 Dirac sector is the 4D Casimir-nonzero sector (or 8D in L+R: 4D + 4D = 8D? Check!)
U16_0 = np.block([[Uh([0,0,0], Lq), np.zeros((8,8))], [np.zeros((8,8)), S8 @ Uh([0,0,0], Rq) @ S8]])
# Wait: Wlag(k, m) = Mm(m) @ U16(k). Expand around U16(0) = +1? No: project onto spin-1/2 Dirac sector using LB.QL (8x4) & S8 @ LB.QR (8x4)!
# Check: QL (8x4) is orthonormal basis for the 4D spin-1/2 Dirac sector of VL! And in UR_lag = S8 @ VR @ S8, basis is S8 @ QR (8x4)!
# Let's form the 16 x 8 Dirac-spinor projection V_D = blk(QL, S8 @ QR):
V_D = np.block([[LB.QL, np.zeros((8, 4))], [np.zeros((8, 4)), S8 @ LB.QR]])
# Compute kinetic generators K_j = (1 / (i)) d(U16)/dk_j projected onto V_D!
h_fd = 1e-6
K_D = []
for ax in range(3):
    ep = np.zeros(3); ep[ax] = h_fd
    dU = (np.block([[Uh(ep, Lq), np.zeros((8,8))], [np.zeros((8,8)), S8 @ Uh(ep, Rq) @ S8]]) -
          np.block([[Uh(-ep, Lq), np.zeros((8,8))], [np.zeros((8,8)), S8 @ Uh(-ep, Rq) @ S8]])) / (2 * h_fd)
    G_ax = V_D.conj().T @ (dU / (-1j)) @ V_D
    K_D.append(G_ax)
X_D = V_D.conj().T @ X16 @ V_D
# Check Clifford relations: {K_i, K_j} = 1/2 delta_ij I_8 (so K_i = 1/2 alpha_i), and {K_i, X_D} = 0, X_D^2 = I_8!
anti_KX = max(float(np.max(np.abs(K_D[i] @ X_D + X_D @ K_D[i]))) for i in range(3))
cliff_err = max(float(np.max(np.abs(K_D[i] @ K_D[j] + K_D[j] @ K_D[i] - (0.5 if i == j else 0.0) * np.eye(8))))
                for i in range(3) for j in range(3))
x2_err = float(np.max(np.abs(X_D @ X_D - np.eye(8))))
# Also check exact commutator [U16(0), X16] and V_D^H U16(0) V_D:
say(f"  Continuum 8D Dirac spinor (QL (+) S8 QR): X_D^2==I err={x2_err:.2e}, {{K_i, X_D}}==0 err={anti_KX:.2e}, {{K_i, K_j}}==0.5 d_ij err={cliff_err:.2e}")
say(f"  => First-order continuum Hamiltonian in k = q + g A is H_D = sum_j (1/2) alpha_j (p_j + g A_j) + m beta (speed c = 1/2)!")

# Verify exact lattice gauge invariance + Landau levels on 2D torus!
# Fix X16 ordering carefully for 2D lattice unitary:
U16_lat = build_lattice_walk_2d(1, 20, g=1.0, m=0.05, beta=2*math.pi/20)
# Wait: build full lattice M(m) @ U16_lat cleanly using kron on (site x 16-wire):
def build_2d_exact_walk(Lx, Ly, g, m, Ax_fn, Ay_fn):
    N_s = Lx * Ly
    def idx(x, y): return (x % Lx) * Ly + (y % Ly)
    def mk_Tp(axis, A_fn):
        Tp = np.zeros((N_s, N_s), dtype=complex)
        dx, dy = (1, 0) if axis == 0 else (0, 1)
        for x in range(Lx):
            for y in range(Ly):
                Tp[idx(x + dx, y + dy), idx(x, y)] = np.exp(1j * g * A_fn(x, y))
        return Tp, Tp.conj().T
    T0p, T0m = mk_Tp(0, Ax_fn)
    T1p, T1m = mk_Tp(1, Ay_fn)
    def F_16(Tp, Tm, axis):
        M_p = np.diag([0]*16) # wait Lq vs Rq on 4x4 subblocks:
        PLp = 0.5*(np.eye(4)+1j*Lq[axis]); PLm = 0.5*(np.eye(4)-1j*Lq[axis])
        PRp = 0.5*(np.eye(4)+1j*Rq[axis]); PRm = 0.5*(np.eye(4)-1j*Rq[axis])
        P16_p = np.zeros((16, 16), dtype=complex)
        P16_m = np.zeros((16, 16), dtype=complex)
        for blk_i, M4p, M4m in [(0, PLp, PLm), (4, PLp, PLm), (8, PRp, PRm), (12, PRp, PRm)]:
            P16_p[blk_i:blk_i+4, blk_i:blk_i+4] = M4p
            P16_m[blk_i:blk_i+4, blk_i:blk_i+4] = M4m
        return np.kron(Tp, P16_p) + np.kron(Tm, P16_m)
    # Build A and B parts cleanly:
    F0 = F_16(T0p, T0m, 0)
    F1 = F_16(T1p, T1m, 1)
    # In 16-wire basis per site: top 4 of each 8-block uses F1 @ F0, bottom 4 uses F0 @ F1!
    I4 = np.eye(4); Z4 = np.zeros((4,4))
    P_A = np.kron(np.eye(N_s), np.kron(np.eye(2), LB.blk(I4, Z4)))
    P_B = np.kron(np.eye(N_s), np.kron(np.eye(2), LB.blk(Z4, I4)))
    AB_16 = P_A @ (F1 @ F0) + P_B @ (F0 @ F1)
    # Conjugate L-block by (Rev, S8) and R-block by (S8 Rev S8, S8) -> U16_loc:
    U16_left_op = np.block([[Rev, np.zeros((8,8))], [np.zeros((8,8)), S8 @ Rev]])
    U16_right_op = np.block([[S8, np.zeros((8,8))], [np.zeros((8,8)), np.eye(8)]])
    U_site = np.kron(np.eye(N_s), U16_left_op) @ AB_16 @ np.kron(np.eye(N_s), U16_right_op)
    # Wait: check at beta=0 against direct Fourier Wlag(k, m)!
    Mm_16 = np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
    return np.kron(np.eye(N_s), Mm_16) @ U_site

# Check beta=0 match vs Fourier Wlag(k, m) and exact gauge covariance!
L_t = 24
U_free = build_2d_exact_walk(1, L_t, g=1.0, m=0.05, Ax_fn=lambda x,y: 0.0, Ay_fn=lambda x,y: 0.0)
assert np.allclose(U_free @ U_free.conj().T, np.eye(16*L_t)), "U_free not unitary!"
# Random gauge chi(x, y): A'_x = A_x + chi(x+1,y) - chi(x,y), A'_y = A_y + chi(x,y+1) - chi(x,y)
rng = np.random.default_rng(7)
chi_grid = rng.uniform(-1, 1, size=(4, 6))
beta0 = 2 * math.pi / 6
Ax0 = lambda x, y: -beta0 * (y % 6)
Ay0 = lambda x, y: 0.0
Ax1 = lambda x, y: Ax0(x, y) + chi_grid[(x+1)%4, y%6] - chi_grid[x%4, y%6]
Ay1 = lambda x, y: Ay0(x, y) + chi_grid[x%4, (y+1)%6] - chi_grid[x%4, y%6]
Ug0 = build_2d_exact_walk(4, 6, g=1.0, m=0.05, Ax_fn=Ax0, Ay_fn=Ay0)
Ug1 = build_2d_exact_walk(4, 6, g=1.0, m=0.05, Ax_fn=Ax1, Ay_fn=Ay1)
G_phase = np.diag(np.repeat([np.exp(1j * 1.0 * chi_grid[x, y]) for x in range(4) for y in range(6)], 16))
gauge_err = float(np.max(np.abs(Ug1 - G_phase @ Ug0 @ G_phase.conj().T)))
say(f"  Exact discrete gauge covariance max |U(A+dchi) - G U(A) G^+| = {gauge_err:.2e}")

# Landau levels at flux beta = 2*pi / 60 (1-D Fourier in x, k_x = 0, Ly = 60, m = 0.02)!
Ly = 60; beta_L = 2 * math.pi / Ly; m_L = 0.02
# For k_x = 0: replace T0p -> diag_y(exp(i g A_x(y))), where A_x(y) = -beta_L * y (and wrap? At Lx=1 periodic in x, k_x=0 simply shifts phase by e^{i g A_x(y)}!)
U_ll = build_2d_exact_walk(1, Ly, g=1.0, m=m_L, Ax_fn=lambda x, y: -beta_L * (y % Ly), Ay_fn=lambda x, y: 0.0)
# Notice at y = Ly-1 -> 0, T1 has wrap discontinuity in Landau gauge; flux through y=Ly-1 strip is +beta_L - 2*pi == beta_L mod 2*pi!!
# So uniform flux beta_L = 2*pi/60 holds at EVERY SINGLE plaquette on the 1 x 60 cylinder!
ev_ll = np.sort(np.abs(np.angle(np.linalg.eigvals(U_ll))))
# Wait: also verify unitary U_ll and extract low-lying positive eigenphases (around 0..0.5, noting there is also the U16(0)=-1 band around pi-m!)
# Project onto the 8D spin-1/2 Dirac subspace across all Ly sites:
P_D_lat = np.kron(np.eye(Ly), V_D @ V_D.conj().T)
evals_ll, evecs_ll = np.linalg.eig(U_ll)
dirac_wts = np.sum(np.abs(P_D_lat @ evecs_ll)**2, axis=0).real
angs_ll = np.abs(np.angle(evals_ll))
dirac_ll = sorted(set(round(float(a), 6) for a, w in zip(angs_ll, dirac_wts) if w > 0.5 and a < 0.8))
flat_ll = sorted(set(round(float(a), 6) for a, w in zip(angs_ll, dirac_wts) if w <= 0.5 and a < 0.8))
preds_half = [round(math.sqrt(m_L**2 + n * (beta_L / 2)), 6) for n in range(6)]
preds_full = [round(math.sqrt(m_L**2 + n * beta_L), 6) for n in range(6)]
preds_2beta = [round(math.sqrt(m_L**2 + n * 2 * beta_L), 6) for n in range(6)]
say(f"  Landau levels at beta = 2*pi/{Ly} = {beta_L:.6f}, m={m_L}:")
say(f"    flat/spin-0/1 modes (w_D <= 0.5): {flat_ll[:8]}")
say(f"    Dirac spin-1/2 levels (w_D > 0.5): {dirac_ll[:12]}")
say(f"  Dirac sqrt(m^2 + n * beta/2) [n=0..5]: {preds_half}")
say(f"  Dirac sqrt(m^2 + n * beta)   [n=0..5]: {preds_full}")
say(f"  Dirac sqrt(m^2 + 2*n * beta) [n=0..5]: {preds_2beta}")
RES["part_a"] = dict(gauge_err=gauge_err, beta=beta_L, m=m_L, dirac_landau=dirac_ll[:12], flat_landau=flat_ll[:8], preds_half=preds_half, preds_full=preds_full, preds_2beta=preds_2beta)

# ==============================================================================
# (b) Momentum vs link potential: wavepacket drift
# ==============================================================================
say("\n=== (b) Link potential vs momentum: drift observable ===")
# Consider uniform theta = [0.05, 0, 0] with g != 0 (say g = 1) vs g = 0 at m = 0.05:
# In the U16(0) = +1 sector, at k_0 = g * theta_0 = 0.05, the group velocity is d omega / d q_0 = c^2 k_0 / sqrt(m^2 + c^2 k_0^2)!
# With 16x16 Wlag(k, m):
q_unif = np.array([0.05, 0.0, 0.0])
m_b = 0.05
# Compare d omega / d q_0 at q_0 = 0.05:
eps_q = 1e-5
ang_p = np.sort(np.angle(np.linalg.eigvals(Wlag(q_unif + [eps_q, 0, 0], m_b))))
ang_m = np.sort(np.angle(np.linalg.eigvals(Wlag(q_unif - [eps_q, 0, 0], m_b))))
v_drift = (ang_p - ang_m) / (2 * eps_q)
# Extract +omega around +sqrt(m^2 + k^2/4):
ang_0 = np.sort(np.angle(np.linalg.eigvals(Wlag(q_unif, m_b))))
low_pos = [(round(float(a), 6), round(float(v), 6)) for a, v in zip(ang_0, v_drift) if 0.01 < a < 0.5]
say(f"  Uniform theta=[0.05,0,0], g=1, m=0.05: positive Dirac modes (omega, v_group = d omega/dq): {low_pos}")
# Also check over 30 ticks with ring gains (say ring 0 or ring 2):
# If theta_j is uniform momentum, day drift per 30 ticks = sum_t g_t * v_group(g_t theta)!
# Wait: for ring 2, AB = (-6, 9) => net sum_{t=0}^29 g_t = -6 + 9 = +3! Even more: sum_t g_t = 0 on ring 22 (-15, 15)!
# Whereas if theta_j is a constant PURE-GAUGE link potential A_j(x) = theta_j:
# In canonical coordinates, W(A) = diag(e^{-i g A.x}) W(0) diag(e^{i g A.x}), so velocity operator v_phys = (p - g A)/m IS UNCHANGED (zero drift for a wavepacket at physical momentum p - g A = 0)!
say("  Pure gauge A=const has Phi=0 (F_jk = 0): zero Lorentz force, zero physical drift for zero kinetic momentum; whereas B = curl A != 0 creates Landau levels!")
RES["part_b"] = dict(uniform_theta_modes=low_pos)

# ==============================================================================
# (c) Colour-blindness: 3 colour-Weyl images of closing root on 240 roots & walk dispersion
# ==============================================================================
say("\n=== (c) Colour-blindness in Reading B (orbit4) & Reading A ===")
alpha1 = np.array([1,0,0,0,0,0,0,0], dtype=int)
alpha3 = np.array([0,0,1,0,0,0,0,0], dtype=int)
alpha4 = np.array([0,0,0,1,0,0,0,0], dtype=int)
v_orbit_B = [alpha4, alpha4 + alpha3, alpha4 + alpha3 + alpha1]
RB = ln9.load_reading_b()
LAB_B = RB['labels']
# Verify net bit (1/3) sum_{c=0}^2 <r, v_c> == -Q(r) on all 240 roots:
diffs_B = [sum(ip(R[i], vc) for vc in v_orbit_B) + 3 * LAB_B[i]['Q'] for i in range(240)]
say(f"  Reading B orbit4: max |(sum_{{c=0}}^2 <r, v_c>) + 3*Q| across 240 roots = {max(abs(x) for x in diffs_B)}")

# Also find the colour-Weyl orbit of vBit in Reading A (conjugate orbit4 by g8^-1)!
g8 = np.array([
 [0,-1,-1,2,0,-1,0,0],[-1,-1,-1,3,-1,0,-1,0],[-1,-2,-1,4,-1,-1,0,-1],
 [-2,-3,-2,6,-1,-1,-1,-1],[-2,-2,-1,4,0,-1,-1,-1],[-1,-2,-1,3,0,0,-1,-1],
 [-1,-1,-1,2,0,0,0,-1],[-1,-1,0,1,0,0,0,0]
], dtype=int)
g8_inv = np.rint(np.linalg.inv(g8)).astype(int)
v_orbit_A = [g8.T @ C @ vc @ g8_inv if False else np.rint(np.linalg.inv(g8)).astype(int) @ vc for vc in v_orbit_B]
# Check if v_orbit_A[0] == g8^-1 alpha4 (= W^-1 theta)
# Actually in H-frame g8 * W = H * g8, <g8 r, alpha4> = <r, g8^-1 alpha4>, and Q_A vs Q_B?
# Wait: remember g8 maps Reading A roots to Reading B roots, EXCEPT Q_A != Q_B(g8 r) everywhere? Wait: let's check both!
LA = ln9.RA['labels']
# Colour reflections in Reading A are refl(cA1), refl(cA2):
cA1 = np.array([0,0,0,0,0,0,1,0], dtype=int)
cA2 = np.array([0,0,0,0,0,0,0,1], dtype=int)
# Reading A closing root v_A = W^-1 theta8:
W_inv = np.rint(np.linalg.inv(ln9.W_MAT)).astype(int)
vA = W_inv @ ln9.THETA8.astype(int)
# Check Weyl orbit of vA under <refl(cA1), refl(cA2)>!
def refl_v(s, v): return v - ip(v, s) * s
orb_vA = []
q_bfs = [vA]
while q_bfs:
    u = q_bfs.pop(0)
    if any((u == x).all() for x in orb_vA): continue
    orb_vA.append(u)
    q_bfs.append(refl_v(cA1, u))
    q_bfs.append(refl_v(cA2, u))
say(f"  Reading A colour Weyl orbit of vA = W^-1 theta8: size={len(orb_vA)}")
for u in orb_vA:
    say("   ", u.tolist())
sum_A_vals = collections.Counter(sum(ip(R[i], u) for u in orb_vA) for i in range(240))
# Check sum_A vs -3 Q_A or f!
diffs_A_Q = set(sum(ip(R[i], u) for u in orb_vA) + 3 * LA[i]['Q'] for i in range(240))
diffs_A_Y = set((sum(ip(R[i], u) for u in orb_vA), str(LA[i]['Q']), str(LA[i]['T3']), str(LA[i]['Y']), LA[i]['f']) for i in range(240))
say(f"  Reading A sum(orb_vA) + 3*Q_A values: {sorted(str(x) for x in diffs_A_Q)}")

# Walk dispersion test in Reading B under 3-thirds colour-Weyl step:
# Rule 1 (one 3-subtick / 3-axis step using (g0, g1, g2) = (<r, v_c> for c=0,1,2)):
# For one root r of a given (kind, Q, colour): apply 3 steps with bits (g0, g1, g2) * q/3 along the 3 axes,
# OR 3 consecutive ticks along all 3 axes with bit g_c / 3! Test BOTH!
def three_tick_thirds_op(g_triple, q, m=0.05):
    """Apply 3 sub-ticks with gains g_0/3, g_1/3, g_2/3 and mass m/3 (so total effective step matches 1 tick)."""
    U = np.eye(16, dtype=complex)
    for gc in g_triple:
        U = Wlag((gc / 3.0) * np.asarray(q, float), m / 3.0) @ U
    return U

def one_tick_axis_bits_op(g_triple, q, m=0.05):
    """Apply g_c on axis c (thirds of a tick): k_c = g_c * q_c."""
    k = np.array([g_triple[0]*q[0], g_triple[1]*q[1], g_triple[2]*q[2]], float)
    return Wlag(k, m)

say("\n  Walk dispersion on Reading B roots under 3-colour orbit4:")
# Test representative roots in Reading B: e^c (Q=1, col=(0,0)), d^c (Q=1/3, 3 colours), u^c (Q=-2/3, 3 colours), u (Q=2/3, 3 colours), d (Q=-1/3, 3 colours)
samples_B = []
for cls_want in ('matter(e^c[1])', 'matter(d^c[1])', 'matter(u^c[1])', 'matter(u[1])', 'matter(d[1])'):
    roots_c = [i for i in range(240) if LAB_B[i]['cls'] == cls_want]
    for ri in roots_c:
        gt = tuple(ip(R[ri], vc) for vc in v_orbit_B)
        # Compute 3-tick thirds dispersion along x=[1,0,0] and xyz=[1,1,1]/sqrt(3) at q=1e-3
        qmag = 1e-3
        # Note U(0) = Wlag(0, m/3)^3 has eigenvalues +-m (within pi/2)
        ux = three_tick_thirds_op(gt, [qmag, 0, 0], m=0.05)
        ud = three_tick_thirds_op(gt, [qmag/math.sqrt(3)]*3, m=0.05)
        angx = np.sort([a for a in np.angle(np.linalg.eigvals(ux)) if 0.04 < a < 0.2])
        angd = np.sort([a for a in np.angle(np.linalg.eigvals(ud)) if 0.04 < a < 0.2])
        cx = [round(float((a - 0.05)/qmag**2), 6) for a in angx]
        cd = [round(float((a - 0.05)/qmag**2), 6) for a in angd]
        # Also compare with uniform charge -Q in all 3 subticks ((-Q,-Q,-Q)):
        q_float = float(LAB_B[ri]['Q'])
        ux_Q = three_tick_thirds_op((-q_float, -q_float, -q_float), [qmag, 0, 0], m=0.05)
        cx_Q = [round(float((a - 0.05)/qmag**2), 6) for a in np.sort([a for a in np.angle(np.linalg.eigvals(ux_Q)) if 0.04 < a < 0.2])]
        # Also test one-tick axis-split (g0 qx, g1 qy, g2 qz):
        ax_x = np.sort([a for a in np.angle(np.linalg.eigvals(one_tick_axis_bits_op(gt, [qmag, 0, 0], m=0.05))) if 0.04 < a < 0.2])
        ax_y = np.sort([a for a in np.angle(np.linalg.eigvals(one_tick_axis_bits_op(gt, [0, qmag, 0], m=0.05))) if 0.04 < a < 0.2])
        ax_z = np.sort([a for a in np.angle(np.linalg.eigvals(one_tick_axis_bits_op(gt, [0, 0, qmag], m=0.05))) if 0.04 < a < 0.2])
        cax = (round(float((ax_x[-1]-0.05)/qmag**2), 6), round(float((ax_y[-1]-0.05)/qmag**2), 6), round(float((ax_z[-1]-0.05)/qmag**2), 6))
        samples_B.append(dict(cls=cls_want, Q=str(LAB_B[ri]['Q']), col_w=str(LAB_B[ri]['col_w']), gt=gt,
                              sub3_cx_max=cx[-1], pureQ_cx_max=cx_Q[-1], sum_g2=sum(x*x for x in gt), three_Q2=round(3*q_float**2, 4),
                              axis_g_c=cax))
        say(f"    {cls_want:15} Q={str(LAB_B[ri]['Q']):5} gt={str(gt):12}: 3-subtick max_cx={cx[-1]:8.5f} (pure -Q={cx_Q[-1]:8.5f}), sum_g^2={sum(x*x for x in gt)} vs 3Q^2={3*q_float**2:.3f} | axis={cax}")

RES["part_c"] = dict(max_err_RB_3Q=max(abs(x) for x in diffs_B), len_orb_vA=len(orb_vA),
                     diffs_A_Q=[str(x) for x in sorted(diffs_A_Q)], samples_B=samples_B)

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
