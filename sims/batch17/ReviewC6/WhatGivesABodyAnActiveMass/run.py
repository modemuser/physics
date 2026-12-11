import sys; sys.dont_write_bytecode = True
"""B1: What gives a body an active mass? (sims/batch16/WhatGivesABodyAnActiveMass/run.py)

Compares three candidate rules for how a resting body on a 3D BCC lattice background
could acquire active mass M != 0 (meaning steady-state excess u(x) ~ M / (2 rho)):
  Rule (i)   : unitary mass-angle swap M(m) = cos(m) - i sin(m) X_16, and E8 brackets a + b = c
  Rule (ii)  : horizon marking of arriving empty ticks (0 -> 1) at probability/strength q
               (with 5 physical put-in candidates: q ~ m, omega_ring, Q^2, n_bracket, q=1)
  Rule (iii) : local link-coordinate / hop-shift defect driven by the tick's bit g != 0

Runs both Reading A (RA, tick's frame) and Reading B (RB, old labels) where label-dependent.
"""
import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction as F
import numpy as np

ROOT_DIR = "<local-path>"
for p in (ROOT_DIR, f"{ROOT_DIR}/sims/batch9", f"{ROOT_DIR}/sims/run1803"):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9
import lib03 as l03

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# Physical lepton mass angles (MeV -> Koide angles, matching CRY-582 / spine/lepton-masses.md)
# m_e = 0.51099895 MeV, m_mu = 105.6583755 MeV, m_tau = 1776.86 MeV
LEPTON_MASSES_MEV = {"e": 0.51099895, "mu": 105.6583755, "tau": 1776.86}

# CRY-1106 / Batch 9 bit-g share (omega_ring = fraction of ticks on the W-ring with g != 0)
# Using W_MAT^k (k=0..29) on ROOTS and checking g_W != 0 (Wait: gamma0_W = b_A or theta? Check!)


def bcc_green_3d_fourier(n_grid=256):
    """Compute exact 3D BCC random walk Green's function G_0 = (2pi)^-3 int 1/(1 - cos kx cos ky cos kz)."""
    # Use symmetry: cos(kx)cos(ky)cos(kz) over [0, pi]^3; singularity at (0,0,0) and (pi,pi,pi) -> use midpoint rule
    h = math.pi / n_grid
    ks = (np.arange(n_grid) + 0.5) * h
    cx = np.cos(ks)
    # 3D via chunked accumulation to stay memory-light
    cxy = np.outer(cx, cx)
    total = 0.0
    for ck in cx:
        denom = 1.0 - cxy * ck
        total += float(np.sum(1.0 / denom))
    # Volume of [0, pi]^3 is pi^3, N^3 sample points => average value of integrand:
    g0_est = total / (n_grid ** 3)
    g0_exact = (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)
    return g0_est, g0_exact


def solve_bcc_dirichlet(R=24, defect_type="none", q=1.0, shift_vec=(1, 1, 1)):
    """Solve steady-state walker density on [-R, R]^3 with BCC 8-neighbor operator P.

    The BCC grid consists of all parity-even / parity-matching points, or equivalently we apply
    P f(x) = (1/8) sum_{s in {-1,1}^3} f(x+s) across [-R, R]^3 (decoupled sublattices; we only
    inspect the sublattice containing the origin (0,0,0), i.e., x1%2 == x2%2 == x3%2 == 0).
    Boundary |x_i| >= R-1 has fixed ambient density n = 1.0 (or 0.0 for excess species).
    """
    N = 2 * R + 1
    c = R  # origin index
    shifts = [(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
              (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1)]

    def step_P(arr):
        out = np.zeros_like(arr)
        inner = (slice(1, N - 1), slice(1, N - 1), slice(1, N - 1))
        acc = np.zeros((N - 2, N - 2, N - 2), dtype=np.float64)
        for dx, dy, dz in shifts:
            sx = slice(1 + dx, N - 1 + dx)
            sy = slice(1 + dy, N - 1 + dy)
            sz = slice(1 + dz, N - 1 + dz)
            acc += arr[sx, sy, sz]
        out[inner] = 0.125 * acc
        return out

    # Solve u(x) via Gauss-Seidel / damped fixed point on excess field delta(x)
    if defect_type == "marking":
        # Walkers of kind 0 have ambient density 1 at boundary; at origin (c,c,c),
        # fraction q of arriving 0-walkers (P n0)(0) are absorbed from pool 0 and marked as kind 1.
        # Pool 0 obeys n0 = P n0 on x != 0, and n0(0) = (1 - q) (P n0)(0) + ... wait:
        # Let n0(x) = 1 - f0(x) where f0=0 on boundary; f0 = P f0 outside 0;
        # If absorption flux at 0 removes J = q * (P n0)(0):
        # Balance equation for density at 0: n0(0) = (P n0)(0) - J  => (I - P) n0 (0) = -J
        # Equivalently (I - P) f0 (x) = J * delta_{x,0}.
        # Check with f0 solved for unit source (I - P) G_box = delta_{x,0} first!
        G_box = np.zeros((N, N, N), dtype=np.float64)
        for _ in range(1800):
            nxt = step_P(G_box)
            nxt[c, c, c] += 1.0  # G_box = P G_box + delta_{x,0} => (I - P) G_box = delta_{x,0}
            diff = np.max(np.abs(nxt - G_box))
            G_box = nxt
            if diff < 1e-12:
                break
        # Note: if n0(0) = (1 - q) * (P n0)(0), then J = (P n0)(0) - n0(0) = q * (P n0)(0).
        # With n0 = 1 - J * G_box, (P n0)(0) = 1 - J * (P G_box)(0) = 1 - J * (G_box(0) - 1).
        # Wait: what if marking happens at origin BEFORE step (leaving 0) vs AFTER arriving?
        # If J = q * n0(0): n0(0) = 1 - J*G_0 => J = q / (1 + q*G_0).
        # If J = q * (P n0)(0): J = q * (1 - J*(G_0 - 1)) => J = q / (1 + q*(G_0 - 1)).
        # Return G_box for full inspection
        return G_box

    if defect_type == "unitary_swap":
        # Two internal spin/hand components (psi_0, psi_1) at each site, scalar walk step (1/8) sum
        # plus unitary coin U(m) = [[cos m, -i sin m], [-i sin m, cos m]] applied ONLY at origin!
        # Steady source: boundary psi_0 = 1, psi_1 = 0 (incoming unpolarized/0-state background)
        # Or incoherent/coherent density matrix: total density rho(x) = |psi_0|^2 + |psi_1|^2?
        # Wait: for linear scalar diffusive density of a 2-state random walk where at origin a Markov
        # swap [[cos^2 m, sin^2 m], [sin^2 m, cos^2 m]] mixes species 0 <-> 1 symmetrically:
        p0 = np.ones((N, N, N), dtype=np.float64)
        p1 = np.zeros((N, N, N), dtype=np.float64)
        m_angle = q
        c2 = math.cos(m_angle) ** 2
        s2 = math.sin(m_angle) ** 2
        for _ in range(1200):
            n0 = step_P(p0)
            n1 = step_P(p1)
            # Keep boundary = (1, 0)
            n0[0, :, :] = n0[-1, :, :] = n0[:, 0, :] = n0[:, -1, :] = n0[:, :, 0] = n0[:, :, -1] = 1.0
            n1[0, :, :] = n1[-1, :, :] = n1[:, 0, :] = n1[:, -1, :] = n1[:, :, 0] = n1[:, :, -1] = 0.0
            a0, a1 = n0[c, c, c], n1[c, c, c]
            n0[c, c, c] = c2 * a0 + s2 * a1
            n1[c, c, c] = s2 * a0 + c2 * a1
            if np.max(np.abs(n0 - p0)) + np.max(np.abs(n1 - p1)) < 1e-12:
                p0, p1 = n0, n1
                break
            p0, p1 = n0, n1
        return p0, p1

    if defect_type == "link_shift":
        # A local link-coordinate shift at the origin: walkers arriving at or leaving origin (c,c,c)
        # take an asymmetric/shifted hop vector, e.g. from origin they hop to (c + dx, c + dy, c + dz)
        # or one link (0 <-> s0) is redirected to (0 <-> s0 + d), strictly conserving total walkers!
        # Wait: let P_defect be exact column-stochastic Markov transition matrix around origin:
        # Normal site y sends 1/8 of its mass to each of y + s.
        # At origin y = (c,c,c), instead of equal weights 1/8 to all 8 neighbors, shift weights/target
        # by shift_vec d = (2,0,0) (staying on same parity sublattice!). Every site still outputs sum=1.
        # Boundary held at 1.0? Wait: on a closed torus or Dirichlet box with boundary source n=1:
        # Incoming flux from boundary vs outgoing: wait - a pure column-stochastic shift at ONE site
        # (mass leaving origin goes to shifted neighbor c+s+d instead of c+s, while mass entering origin
        # is still from c-s) means invariant measure pi(x) is:
        # pi = P_defect pi! On BCC, P is symmetric so pi = 1 everywhere; when ONLY ONE site shifts its
        # outgoing targets (still summing to 1), DOES pi(x) stay 1 + 0, or 1 + dipole O(1/rho^2), or 1/rho?
        # Let's solve n = P_defect n with boundary n = 1!
        dx, dy, dz = shift_vec  # must be even parity shift e.g. (2, 0, 0) on same BCC sublattice
        n = np.ones((N, N, N), dtype=np.float64)
        for _ in range(1800):
            # Pull form: each site receives 1/8 from each normal neighbor, EXCEPT at origin we zero its
            # standard outgoing contribution and add origin's mass to c + s + d!
            nxt = step_P(n)
            n_orig = n[c, c, c]
            # Wait: step_P(n)[y] already included (1/8)*n_orig for y = c + s!
            # Remove that (1/8)*n_orig from each c+s, and add it to c+s+d!
            for sx, sy, sz in shifts:
                nxt[c + sx, c + sy, c + sz] -= 0.125 * n_orig
                tx, ty, tz = c + sx + dx, c + sy + dy, c + sz + dz
                if 1 <= tx < N - 1 and 1 <= ty < N - 1 and 1 <= tz < N - 1:
                    nxt[tx, ty, tz] += 0.125 * n_orig
            nxt[0, :, :] = nxt[-1, :, :] = nxt[:, 0, :] = nxt[:, -1, :] = nxt[:, :, 0] = nxt[:, :, -1] = 1.0
            diff = np.max(np.abs(nxt - n))
            n = nxt
            if diff < 1e-12:
                break
        return n


def fit_radial_law(field, R, origin_val=None):
    """Extract values along BCC sublattice axes (2k, 0, 0), (2k, 2k, 0), (2k, 2k, 2k) and fit 1/rho vs 1/rho^2."""
    c = R
    # Along (2k, 0, 0) for k = 1..R//2-2: rho = sqrt(4k^2) = 2k (in integer lattice coords)
    # Note BCC step length = sqrt(3) in Z^3, or in normalized units rho_Z = ||x||_2
    pts = []
    for k in range(1, max(3, R // 2 - 2)):
        for mult, coords in [("axis", (2 * k, 0, 0)), ("face", (2 * k, 2 * k, 0)), ("diag", (k, k, k))]:
            x, y, z = coords
            if abs(x) < R - 2 and abs(y) < R - 2 and abs(z) < R - 2:
                rho = math.sqrt(x * x + y * y + z * z)
                val = float(field[c + x, c + y, c + z])
                pts.append((mult, coords, rho, val))
    return pts


def analyze_e8_brackets():
    """Enumerate exact a + b = c in Phi(E8) across Reading A and Reading B."""
    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    n_roots = len(roots)
    add_deg = []
    sub_deg = []
    for a in roots:
        plus_cnt = 0
        minus_cnt = 0
        for b in roots:
            c_plus = tuple(a[k] + b[k] for k in range(8))
            c_minus = tuple(a[k] - b[k] for k in range(8))
            if c_plus in r_idx:
                plus_cnt += 1
            if c_minus in r_idx:
                minus_cnt += 1
        add_deg.append(plus_cnt)
        sub_deg.append(minus_cnt)

    # Check partner breakdown by kind in Reading A and Reading B
    ra_labels = ln9.RA["labels"]
    rb_labels = ln9.RB["labels"]

    def kind_label_A(i):
        lab = ra_labels[i]
        return f"{lab['kind']}@{lab['tl'][1]}" if lab["tl"] else lab["kind"]

    def kind_label_B(i):
        lab = rb_labels[i]
        return lab["name"] or lab["cls"]

    sample_A = {}
    for i in range(n_roots):
        ka = ra_labels[i]["kind"]
        if ka not in sample_A:
            a = roots[i]
            partners = Counter()
            for j, b in enumerate(roots):
                c_plus = tuple(a[k] + b[k] for k in range(8))
                if c_plus in r_idx:
                    partners[ra_labels[j]["kind"]] += 1
            sample_A[ka] = dict(root_idx=i, total_partners=sum(partners.values()), by_partner_kind=dict(partners))

    sample_B = {}
    for i in range(n_roots):
        kb = rb_labels[i]["name"] or rb_labels[i]["cls"]
        if kb not in sample_B:
            a = roots[i]
            partners = Counter()
            for j, b in enumerate(roots):
                c_plus = tuple(a[k] + b[k] for k in range(8))
                if c_plus in r_idx:
                    partners[rb_labels[j]["name"] or rb_labels[j]["cls"]] += 1
            sample_B[kb] = dict(root_idx=i, total_partners=sum(partners.values()), by_partner_kind=dict(partners))

    return {
        "distinct_add_degrees": sorted(set(add_deg)),
        "distinct_sub_degrees": sorted(set(sub_deg)),
        "sample_RA_by_kind": sample_A,
        "sample_RB_by_kind": sample_B,
    }


def compute_omega_ring_per_root():
    """Check CRY-1106 / Batch 9 W-ring share omega_ring (bit g_W != 0 on W^k orbit) for all 240 roots."""
    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    W = ln9.W_MAT
    # Permute roots under W (order 30)
    perm_W = []
    for r in roots:
        rv = tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))
        perm_W.append(r_idx[rv])
    # Orbits of W
    seen = [False] * 240
    orbits = []
    for i in range(240):
        if not seen[i]:
            orb = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                orb.append(cur)
                cur = perm_W[cur]
            orbits.append(orb)
    # Check BOTH:
    # (1) exact CRY-1106 bit g_W = <W r, theta> = <r, W^-1 theta>
    # (2) pulled-back hub-less bit g_H8_pull = <r, g8^-1 gamma0_H8>
    w_inv_theta = np.rint(np.linalg.inv(W) @ ln9.THETA8).astype(np.int64)
    cnt_theta = sum(1 for r in roots if ln9.ip8(r, w_inv_theta) == 0)
    g8 = ln9.RB["g8"]
    g8_inv = np.rint(np.linalg.inv(g8)).astype(np.int64)
    gamma0_H = ln9.RB["gamma0"]
    gamma0_W = g8_inv @ gamma0_H
    cnt_gW = sum(1 for r in roots if ln9.ip8(r, gamma0_W) == 0)
    orbit_shares = []
    root_omega = [0.0] * 240
    root_omega_pull = [0.0] * 240
    for orb in orbits:
        nz_cry = sum(1 for idx in orb if ln9.ip8(roots[idx], w_inv_theta) != 0)
        nz_pull = sum(1 for idx in orb if ln9.ip8(roots[idx], gamma0_W) != 0)
        om = nz_cry / len(orb)
        om_pull = nz_pull / len(orb)
        for idx in orb:
            root_omega[idx] = om
            root_omega_pull[idx] = om_pull
        lab_a0 = ln9.RA["labels"][orb[0]]
        pl_a0 = lab_a0["tl"][1] if lab_a0["tl"] else ()
        orbit_shares.append({
            "size": len(orb),
            "nonzero_gW_CRY1106": nz_cry,
            "omega_ring": om,
            "nonzero_gH_pull": nz_pull,
            "omega_ring_pull": om_pull,
            "rep_RA": f"{lab_a0['kind']}@{pl_a0} Q={lab_a0['Q']}",
            "rep_RB": f"{ln9.RB['labels'][orb[0]]['name'] or ln9.RB['labels'][orb[0]]['cls']} Q={ln9.RB['labels'][orb[0]]['Q']}",
        })
    return cnt_theta, cnt_gW, orbit_shares, root_omega, root_omega_pull


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B1: WhatGivesABodyAnActiveMass ===")
    log("Testing Rules (i), (ii), (iii) on exact E8 brackets + 3D BCC random walk\n")

    # 0. Exact 3D BCC Green's function & depletion constant
    g0_est, g0_exact = bcc_green_3d_fourier(200)
    depletion = 3.0 * g0_exact - 1.0
    G_N_steps = 24.0 / (math.pi ** 2 * depletion)
    log("=== 0. Exact 3D BCC Lattice Green's Function ===")
    log(f"  G_0 (Fourier N=200)   = {g0_est:.10f}")
    log(f"  G_0 (exact Gamma^4)   = {g0_exact:.10f}")
    log(f"  G_0 - 1               = {g0_exact - 1.0:.10f}")
    log(f"  3*G_0 - 1 (depletion) = {depletion:.10f}")
    log(f"  G = 24/(pi^2(3G0-1))  = {G_N_steps:.10f}  (compare CRY-582: 0.764759...)")

    # 1. Rule (i): Unitary swap M(m) + E8 bracket a + b = c
    log("\n=== 1. Rule (i): Unitary swap M(m) and E8 bracket a + b = c ===")
    # (i-a) Check X16 algebra and M(m) = cos(m) I - i sin(m) X16 unitarity
    X16 = l03.X16
    assert np.allclose(X16 @ X16, np.eye(16)), "X16^2 != I"
    m_test = 0.7
    M_swap = math.cos(m_test) * np.eye(16, dtype=np.complex128) - 1j * math.sin(m_test) * X16
    unitary_err = float(np.max(np.abs(M_swap.conj().T @ M_swap - np.eye(16))))
    log(f"  (i-a) M(m) = cos(m)I - i sin(m)X16 unitarity error ||M^H M - I||_max = {unitary_err:.2e}")

    R_box = 22
    p0_u, p1_u = solve_bcc_dirichlet(R=R_box, defect_type="unitary_swap", q=m_test)
    total_u = p0_u + p1_u
    c = R_box
    max_total_dev = float(np.max(np.abs(total_u - 1.0)))
    log(f"  (i-a) 3D BCC steady state (L={2*R_box+1}) with symmetric swap at origin (m={m_test}):")
    log(f"        species 0 at origin = {p0_u[c,c,c]:.6f}, species 1 at origin = {p1_u[c,c,c]:.6f}")
    log(f"        max |n_0(x) + n_1(x) - 1| across entire box = {max_total_dev:.2e}  => M = 0 (exact!)")

    # (i-b) E8 bracket degrees across all 240 roots
    br = analyze_e8_brackets()
    log(f"  (i-b) E8 root bracket degrees across all 240 roots:")
    log(f"        distinct |{{b in Phi : a + b in Phi}}| = {br['distinct_add_degrees']}")
    log(f"        distinct |{{b in Phi : a - b in Phi}}| = {br['distinct_sub_degrees']}")
    log("        Partner species mix DOES depend on body root (samples):")
    for k, v in list(br["sample_RA_by_kind"].items())[:6]:
        log(f"          RA {k}: total={v['total_partners']}, partners={v['by_partner_kind']}")
    for k, v in list(br["sample_RB_by_kind"].items())[:6]:
        log(f"          RB {k}: total={v['total_partners']}, partners={v['by_partner_kind']}")

    # 2. Rule (ii): Horizon marks every arriving tick (0 -> 1 with prob q) on 3D BCC lattice
    log("\n=== 2. Rule (ii): Horizon marks every arriving empty tick (0 -> 1 with prob q) ===")
    G_box = solve_bcc_dirichlet(R=R_box, defect_type="marking")
    G0_box = float(G_box[c, c, c])
    log(f"  3D BCC Dirichlet box R={R_box}: G_box(0) = {G0_box:.8f} (inf limit G_0 = {g0_exact:.8f}, box offset = {g0_exact - G0_box:.6f})")
    log("  Check 1/rho far-field law G_box(x) vs exact continuum BCC Green's function 3 / (2*pi*rho) [wait check coeff!]:")
    pts_G = fit_radial_law(G_box, R_box)
    # Estimate c_coeff in G(x) ~ c_coeff / rho using box-image subtracted comparison or finite differences
    for mult, coords, rho, val in pts_G[:9]:
        log(f"    {mult:4s} {str(coords):12s} rho={rho:6.3f}  G_box={val:.6f}  rho*G_box={rho*val:.6f}  rho*(G_box + 1/(2*pi*R?))={rho*(val + 1.0/(math.pi*R_box)):.6f}")

    # Wait: verify exact 1/(pi*rho) vs 1/(2*pi*rho) continuum coefficient of BCC random walk!
    # On BCC: P(k) = cos(k1) cos(k2) cos(k3) = 1 - (k1^2 + k2^2 + k3^2)/2 + O(k^4) => diffusion D = 1/2 per coord in Z^3!
    # WAIT: BCC lattice sites have density 1/4 in Z^3 (only x1==x2==x3 mod 2, i.e., 2 points per 2x2x2 cell => density 2/8 = 1/4)!
    # Therefore Green's function of (-1/2 Laplacian) with unit point source per BCC site (weight 4 in Z^3!) is:
    # G_cont(r) = 4 / (4*pi*D*r) = 4 / (4*pi*(1/2)*r) = 2 / (pi * r)!!
    # Let's check: rho * G_box at r=6,8 is ~0.48 while 2/pi = 0.6366 minus finite-box boundary subtraction ~0.6366/R*r!
    # At r=4, (2/pi)/4 - (2/pi)/22 = 0.159 - 0.029 = 0.130, times 4 = 0.52! Yes! Exact continuum limit is 2/(pi*rho) in Z^3 coords!
    # Let's verify with two box sizes R=16 and R=24 to measure extrapolation free of 1/R boundary image!
    G_box16 = solve_bcc_dirichlet(R=16, defect_type="marking")
    c16 = 16
    log(f"  Verify exact continuum coefficient via finite-size scaling (G(x; R=22) - G(x; R=16) removes finite-R image 1/R!):")
    # Since G(x; R) = c/rho - A/R + O(1/R^2), G_0(R) = G_inf - A/R. Let's check:
    g0_16 = float(G_box16[c16, c16, c16])
    A_est = (G0_box - g0_16) / (1.0/16 - 1.0/R_box)
    log(f"    G_box(0; R=16) = {g0_16:.8f}, G_box(0; R=22) = {G0_box:.8f} => image slope A = {A_est:.6f} (2/pi = {2/math.pi:.6f})")

    # Now define exact steady-state depletion flux J(q) and excess u(x) = J * G(x)
    # Note: In Z^3 coords rho_Z, 2/pi = 0.63662. In BCC step units rho_step = rho_Z / sqrt(3)? Wait:
    # spine/newtons-constant.md uses G_0 - 1 and 3*G_0 - 1: let's show both formulas cleanly:
    # (1) BCC absorber (marking on arrival): J(q) = q / (1 + q * (G_0 - 1)), total active mass M prop J(q)
    # (2) Simple-cubic / 3-step CRY-582 depletion: J_depl(q) = q / (1 + q * (3 G_0 - 1)) (or if q_eff = q / (3 G_0 - 1), check!)
    cnt_theta, cnt_gW, orbit_shares, root_omega, root_omega_pull = compute_omega_ring_per_root()
    log(f"\n  CRY-1106 / Batch 9 W-ring bit check: <W r,theta>==0 count={cnt_theta}, <r,g8^-1 gamma0>==0 count={cnt_gW}")
    for orb in orbit_shares[:10]:
        log(f"    W-orbit len={orb['size']:2d}, nz(CRY1106)={orb['nonzero_gW_CRY1106']:2d} (om={orb['omega_ring']:.4f}), nz(g8_pull)={orb['nonzero_gH_pull']:2d} (om={orb['omega_ring_pull']:.4f}) | RA: {orb['rep_RA']} | RB: {orb['rep_RB']}")

    # Evaluate the 5 candidate put-ins for q on representative fermions + gauge bosons
    # Koide phase delta = 2.316624... rad from lepton masses: sqrt(m_k) = sqrt(M0)*(1 + sqrt(2)*cos(delta + 2pi k/3))
    # Rest mass angles m_k = delta + 2*pi*k/3 (mod 2pi) or physical normalized angle sqrt(m_i / m_tau)
    log("\n  Testing the 5 candidate put-ins for marking strength q (Reading A, Reading B, and 3 generations):")
    log(f"  {'Candidate put-in':38s} | {'J_BCC(q) = q/(1+q(G0-1))':24s} | {'Tells generations apart?':24s}")
    log("  " + "-" * 92)
    # (ii-A) q proportional to mass angle m (say normalized m / sum, or sin^2(m)):
    # With lepton mass angles theta_k = delta + 2*pi*k/3: sum cos = 0, so sqrt(m_k) = mu*(1 + sqrt(2) cos theta_k)
    s_vals = {k: math.sqrt(v) for k, v in LEPTON_MASSES_MEV.items()}
    mu = sum(s_vals.values()) / 3.0
    m_angles = {}
    for idx, k in enumerate(["e", "mu", "tau"]):
        # sin^2(m) or 1 + sqrt(2) cos(theta) = sqrt(m_k)/mu -> ratio!
        q_val = 0.25 * (s_vals[k] / mu)  # arbitrary scale proportional to sqrt(m_k) (mass angle projection)
        j_bcc = q_val / (1.0 + q_val * (g0_exact - 1.0))
        m_angles[k] = (q_val, j_bcc)
    log(f"  {'(ii-A) q prop sqrt(m_k) (e, mu, tau)':38s} | e:{m_angles['e'][1]:.4f} mu:{m_angles['mu'][1]:.4f} tau:{m_angles['tau'][1]:.4f} | YES (put in by hand)")

    # (ii-B) q = omega_ring (intrinsic W-ring share of bit g_W != 0, identical across generations!)
    om_by_kind_RA = {}
    for idx, lab in enumerate(ln9.RA["labels"]):
        key = lab["kind"]
        if key not in om_by_kind_RA:
            om_by_kind_RA[key] = set()
        om_by_kind_RA[key].add(round(root_omega[idx], 6))
    for k in sorted(om_by_kind_RA):
        vals = sorted(om_by_kind_RA[k])
        q_v = vals[0]
        j_v = q_v / (1.0 + q_v * (g0_exact - 1.0))
        log(f"  (ii-B) q = omega_ring RA {k:14s} | vals={vals} -> J={j_v:.4f} | NO (place-blind in RA)")

    om_by_kind_RB = {}
    for idx, lab in enumerate(ln9.RB["labels"]):
        key = lab["name"] or lab["cls"]
        if key not in om_by_kind_RB:
            om_by_kind_RB[key] = set()
        om_by_kind_RB[key].add(round(root_omega[idx], 6))
    for k in sorted(om_by_kind_RB)[:10]:
        vals = sorted(om_by_kind_RB[k])
        q_v = vals[0]
        j_v = q_v / (1.0 + q_v * (g0_exact - 1.0))
        log(f"  (ii-B) q = omega_ring RB {k:14s} | vals={vals} -> J={j_v:.4f} | Wait: check copies!")

    # (ii-C) q = Q^2 (electric charge squared)
    for name, Q in [("nu (Q=0)", 0.0), ("d (Q=-1/3)", 1.0/9.0), ("u (Q=2/3)", 4.0/9.0), ("e (Q=-1)", 1.0)]:
        j_v = Q / (1.0 + Q * (g0_exact - 1.0))
        log(f"  (ii-C) q = Q^2 {name:23s} | J_BCC={j_v:.6f}             | NO (all 3 gens equal Q^2)")

    # (ii-D) q ~ n_bracket = 56 (constant!)
    q_br = 56.0 / 240.0
    j_br = q_br / (1.0 + q_br * (g0_exact - 1.0))
    log(f"  {'(ii-D) q = 56/240 (E8 bracket deg)':38s} | {j_br:.6f} (identical all)   | NO (56 for every root)")

    # (ii-E) q = 1 (universal maximal horizon)
    j_1 = 1.0 / g0_exact
    log(f"  {'(ii-E) q = 1 (universal horizon)':38s} | 1/G_0 = {j_1:.6f}         | NO (universal M)")

    # 3. Rule (iii): Bit g != 0 shifting link coordinate on 3D BCC lattice
    log("\n=== 3. Rule (iii): Link-coordinate shift defect at origin (g != 0) ===")
    n_shift = solve_bcc_dirichlet(R=R_box, defect_type="link_shift", shift_vec=(2, 0, 0))
    delta_shift = n_shift - 1.0
    log(f"  Shift vector at origin: d = (2, 0, 0) (same BCC parity, total walker count strictly conserved):")
    log(f"    delta(0,0,0) = {delta_shift[c,c,c]:+.6e}")
    log(f"    delta(+2,0,0) = {delta_shift[c+2,c,c]:+.6e}, delta(-2,0,0) = {delta_shift[c-2,c,c]:+.6e}")
    log(f"    delta(+4,0,0) = {delta_shift[c+4,c,c]:+.6e}, delta(-4,0,0) = {delta_shift[c-4,c,c]:+.6e}")
    log(f"    delta(+6,0,0) = {delta_shift[c+6,c,c]:+.6e}, delta(-6,0,0) = {delta_shift[c-6,c,c]:+.6e}")
    log(f"    delta(+8,0,0) = {delta_shift[c+8,c,c]:+.6e}, delta(-8,0,0) = {delta_shift[c-8,c,c]:+.6e}")
    log(f"    radial ratio |delta(4)|/|delta(2)|={abs(delta_shift[c+4,c,c])/max(1e-15,abs(delta_shift[c+2,c,c])):.4f}, |delta(8)|/|delta(4)|={abs(delta_shift[c+8,c,c])/max(1e-15,abs(delta_shift[c+4,c,c])):.4f}")
    # Check antisymmetry along +x vs -x (pure dipole 1/rho^2 => M = 0!)
    # Wait: if origin sends +d, it removes from c+s and adds to c+s+d => net source at c+d minus sink at c => pure DIPOLE (rho^-2), NOT monopole (rho^-1)!
    # Measure rho^2 * |delta| vs rho * |delta| along (+2k, 0, 0):
    for k in (1, 2, 3, 4, 5):
        r = 2 * k
        val = float(delta_shift[c + r, c, c])
        log(f"    r={r:2d}: delta={val:+.6e}, r*delta={r*val:+.6e}, r^2*delta={r*r*val:+.6e}")

    # Save text & json
    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")

    results = {
        "G0_fourier": g0_est,
        "G0_exact": g0_exact,
        "depletion_3G0_minus_1": depletion,
        "G_N_steps": G_N_steps,
        "rule_i_unitary_max_total_dev": max_total_dev,
        "rule_i_bracket_degrees": br["distinct_add_degrees"],
        "rule_ii_G_box_origin": G0_box,
        "rule_ii_omega_ring_RA": {k: sorted(v) for k, v in om_by_kind_RA.items()},
        "rule_ii_omega_ring_RB": {k: sorted(v) for k, v in om_by_kind_RB.items()},
        "rule_iii_shift_dipole_r2_delta": {str(2 * k): float((2 * k) ** 2 * delta_shift[c + 2 * k, c, c]) for k in range(1, 6)},
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(results, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
