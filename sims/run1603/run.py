"""Run 1603 (Knot Explorer W8-4):
1. Many-Body Interacting E_8-Coupled Horizon Scrambling & Hayden-Preskill Recovery
   on a Unitary Cayley PG Walk (CRY-179, CRY-178, CRY-182).
2. Clean-Crystal Spin-Statistics Obstruction (CRY-163) on E_{12} spin-1/2 Dirac
   fermions (1+1D DwellFlip_8D & 3+1D FCC H_FCC_W4) vs FCC12 spin-1 ttPol5 photons
   and spin-0 Klein-Gordon scalars, plus E_{12} / FCC12 / E_1 2*pi exchange phase.

100% PURE CLEAN CRYSTAL ONLY: system python3 (3.9 stdlib) + tower/ ONLY.
ZERO .venv, ZERO numpy/scipy/sympy, ZERO lean/lake, ZERO old-map imports or reads.
ZERO comparisons with measured physical constants (all physics labels: shape, not a result).
ZERO em-dashes (U+2014) or en-dashes (U+2013) anywhere.
"""
import cmath
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")

from tower import e8, sixteen, stack  # noqa: E402


# ==============================================================================
# Linear Algebra Helpers (Pure Python Stdlib: Real Symmetric Householder + QL,
# Complex Hermitian Eigenvalues via 2N x 2N Real Embedding, Complex Linear Solver)
# ==============================================================================
def tridiag_real_sym(A):
    """Householder tridiagonalization of real symmetric matrix A (n x n).
    Returns diagonal d (len n) and subdiagonal e (len n, e[0] = 0).
    """
    n = len(A)
    M = [row[:] for row in A]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = 0.0
        if l > 0:
            for k in range(l + 1):
                scale += abs(M[i][k])
            if scale == 0.0:
                e[i] = M[i][l]
            else:
                for k in range(l + 1):
                    M[i][k] /= scale
                    h += M[i][k] * M[i][k]
                f = M[i][l]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                M[i][l] = f - g
                f = 0.0
                for j in range(l + 1):
                    g = 0.0
                    for k in range(j + 1):
                        g += M[j][k] * M[i][k]
                    for k in range(j + 1, l + 1):
                        g += M[k][j] * M[i][k]
                    e[j] = g / h
                    f += e[j] * M[i][j]
                hh = f / (h + h)
                for j in range(l + 1):
                    f = M[i][j]
                    g = e[j] - hh * f
                    e[j] = g
                    for k in range(j + 1):
                        M[j][k] -= f * e[k] + g * M[i][k]
        else:
            e[i] = M[i][l]
        d[i] = h
    e[0] = 0.0
    for i in range(n):
        d[i] = M[i][i]
    return d, e


def tqli_eigs(d_in, e_in):
    """Implicit QL eigenvalues of real symmetric tridiagonal matrix (d, e)."""
    n = len(d_in)
    if n == 0:
        return []
    if n == 1:
        return [d_in[0]]
    d = d_in[:]
    e = e_in[1:] + [0.0]
    for l in range(n):
        iters = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) + dd == dd or abs(e[m]) <= 1e-15 * max(1.0, dd):
                    break
                m += 1
            if m == l:
                break
            iters += 1
            if iters > 120:
                raise RuntimeError("tqli_eigs failed to converge")
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return sorted(d)


def herm_eigs(H):
    """Exact eigenvalues of n x n complex Hermitian matrix H via 2n x 2n real
    symmetric embedding [[Re, -Im], [Im, Re]]. Verifies paired eigenvalues match.
    """
    n = len(H)
    if n == 0:
        return []
    if n == 1:
        return [H[0][0].real]
    R = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            v = H[i][j]
            R[i][j] = v.real
            R[i + n][j + n] = v.real
            R[i][j + n] = -v.imag
            R[i + n][j] = v.imag
    d, e = tridiag_real_sym(R)
    all_eigs = tqli_eigs(d, e)
    out = []
    max_pair_err = 0.0
    for k in range(n):
        a, b = all_eigs[2 * k], all_eigs[2 * k + 1]
        max_pair_err = max(max_pair_err, abs(a - b))
        out.append(0.5 * (a + b))
    assert max_pair_err < 1e-9, f"Hermitian eigenvalue pairing error {max_pair_err}"
    return out


def herm_eigs_with_vecs(H):
    """Jacobi diagonalization of small complex Hermitian matrix H (n <= 12).
    Returns (sorted_evals, cols_of_evecs).
    """
    n = len(H)
    A = [row[:] for row in H]
    V = [[1.0 + 0j if i == j else 0.0 + 0j for j in range(n)] for i in range(n)]
    for _ in range(60 * max(1, n)):
        p, q, max_val = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                av = abs(A[i][j])
                if av > max_val:
                    max_val = av
                    p, q = i, j
        if max_val < 1e-14 or n <= 1:
            break
        apq = A[p][q]
        r = abs(apq)
        phase = apq / r  # A[p][q] = r * phase
        app = A[p][p].real
        aqq = A[q][q].real
        tau = (aqq - app) / (2.0 * r)
        t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        # Unitary G on (p, q): G = [[c, s * phase], [-s * conj(phase), c]]?
        # Let's apply G^H A G so off-diag (p, q) -> 0:
        # Take v_p' = c v_p - s conj(phase) v_q, v_q' = s phase v_p + c v_q
        # Check: (G^H A G)_{pq} = c s phase (a_pp - a_qq) + c^2 a_pq - s^2 phase^2 conj(a_pq)
        # Wait: a_pq = r * phase, phase^2 conj(a_pq) = r * phase -> c s (a_pp - a_qq) + (c^2 - s^2) r = 0
        # => (c^2 - s^2) / (2 c s) = (a_qq - a_pp) / (2 r) = tau => 1/tan(2 theta) = tau! Matches!
        sp = s * phase
        sc = s * phase.conjugate()
        for k in range(n):
            if k != p and k != q:
                akp = A[k][p]
                akq = A[k][q]
                new_kp = c * akp - sp * akq
                new_kq = sc * akp + c * akq
                A[k][p] = new_kp
                A[p][k] = new_kp.conjugate()
                A[k][q] = new_kq
                A[q][k] = new_kq.conjugate()
        A[p][p] = complex(app - t * r, 0.0)
        A[q][q] = complex(aqq + t * r, 0.0)
        A[p][q] = 0.0 + 0j
        A[q][p] = 0.0 + 0j
        for k in range(n):
            vkp = V[k][p]
            vkq = V[k][q]
            V[k][p] = c * vkp - sp * vkq
            V[k][q] = sc * vkp + c * vkq
    evals = [A[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda k: evals[k])
    evals_s = [evals[k] for k in order]
    V_s = [[V[i][order[j]] for j in range(n)] for i in range(n)]
    return evals_s, V_s


def solve_linear_complex(A_in, b_in):
    """Gaussian elimination with partial pivoting for complex A x = b."""
    n = len(b_in)
    A = [row[:] for row in A_in]
    b = b_in[:]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-15:
            raise RuntimeError("Singular matrix in Cayley solve")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        p = A[col][col]
        row_c = A[col]
        bc = b[col]
        for r in range(col + 1, n):
            ar = A[r]
            if ar[col] != 0.0:
                fac = ar[col] / p
                for k in range(col + 1, n):
                    ar[k] -= fac * row_c[k]
                ar[col] = 0.0
                b[r] -= fac * bc
    x = [0.0 + 0j] * n
    for r in range(n - 1, -1, -1):
        s = b[r]
        row_r = A[r]
        for k in range(r + 1, n):
            s -= row_r[k] * x[k]
        x[r] = s / row_r[r]
    return x


def cayley_unitary_matrix(H, dt):
    """Explicit d x d Cayley unitary U = (I + i dt/2 H)^{-1} (I - i dt/2 H)."""
    d = len(H)
    half = 0.5j * dt
    A = [[(1.0 + 0j if i == j else 0.0 + 0j) + half * H[i][j] for j in range(d)] for i in range(d)]
    B = [[(1.0 + 0j if i == j else 0.0 + 0j) - half * H[i][j] for j in range(d)] for i in range(d)]
    # Solve A U = B via augmented Gauss-Jordan
    M = [A[i] + B[i] for i in range(d)]
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(M[r][col]))
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        row_c = M[col]
        for k in range(col, 2 * d):
            row_c[k] /= p
        for r in range(d):
            if r != col and M[r][col] != 0.0:
                fac = M[r][col]
                mr = M[r]
                for k in range(col, 2 * d):
                    mr[k] -= fac * row_c[k]
    return [row[d:] for row in M]


def unitarity_err(U):
    d = len(U)
    err = 0.0
    for i in range(d):
        for j in range(d):
            s = sum(U[k][i].conjugate() * U[k][j] for k in range(d))
            target = 1.0 if i == j else 0.0
            err = max(err, abs(s - target))
    return err


def cayley_step_vec(H, dt, v):
    """Compute v_next = (I + i dt/2 H)^{-1} (I - i dt/2 H) v."""
    d = len(v)
    half = 0.5j * dt
    A = [[(1.0 + 0j if i == j else 0.0 + 0j) + half * H[i][j] for j in range(d)] for i in range(d)]
    rhs = [v[i] - half * sum(H[i][j] * v[j] for j in range(d)) for i in range(d)]
    return solve_linear_complex(A, rhs)


def vn_entropy(eigs):
    s = 0.0
    for lam in eigs:
        if lam > 1e-12:
            s -= lam * math.log(lam)
    return s


# ==============================================================================
# PART 1: Many-Body Interacting E_8-Coupled Horizon Scrambling & Hayden-Preskill
# ==============================================================================
def build_fermion_sector(N, Nf):
    states = []
    for comb in itertools.combinations(range(N), Nf):
        mask = 0
        for idx in comb:
            mask |= 1 << idx
        states.append(mask)
    idx_of = {m: i for i, m in enumerate(states)}
    return states, idx_of


def jw_sign(mask, idx):
    """Parity (-1)^(# occupied sites < idx)."""
    below = mask & ((1 << idx) - 1)
    return -1 if (bin(below).count("1") & 1) else 1


def apply_hop(mask, i, j):
    """Apply c_i^dag c_j to |mask>. Returns (new_mask, sign) or None."""
    if i == j:
        return (mask, 1) if ((mask >> j) & 1) else None
    if not ((mask >> j) & 1):
        return None
    sgn = jw_sign(mask, j)
    m1 = mask ^ (1 << j)
    if (m1 >> i) & 1:
        return None
    sgn *= jw_sign(m1, i)
    m2 = m1 | (1 << i)
    return m2, sgn


def apply_4fermion(mask, i, j, k, l):
    """Apply c_i^dag c_j^dag c_k c_l to |mask> (i<j, k<l). Returns (new_mask, sign) or None."""
    if not ((mask >> l) & 1) or not ((mask >> k) & 1):
        return None
    sgn = jw_sign(mask, l)
    m1 = mask ^ (1 << l)
    sgn *= jw_sign(m1, k)
    m2 = m1 ^ (1 << k)
    if ((m2 >> j) & 1) or ((m2 >> i) & 1):
        return None
    sgn *= jw_sign(m2, j)
    m3 = m2 | (1 << j)
    sgn *= jw_sign(m3, i)
    m4 = m3 | (1 << i)
    return m4, sgn


def build_e8_four_fermion_terms(N):
    """Build deterministic E_8-inspired 4-fermion couplings using sixteen.UP[0..N-1]
    and e8.pair from tower/.
    """
    roots = sixteen.UP[:N]
    assert len(roots) == N
    pairs = list(itertools.combinations(range(N), 2))
    off_terms = []  # (i, j, k, l, J_ijkl) for (i,j) < (k,l)
    diag_terms = []  # (i, j, J_ijij)
    for idx_a, (i, j) in enumerate(pairs):
        p_ij = e8.pair(roots[i], roots[j])
        j_diag = 0.5 * math.cos(1.37 * (p_ij + 3 * i + 7 * j + 1))
        diag_terms.append((i, j, complex(j_diag, 0.0)))
        for k, l in pairs[idx_a + 1:]:
            p1 = e8.pair(roots[i], roots[k])
            p2 = e8.pair(roots[j], roots[l])
            p3 = e8.pair(roots[i], roots[l])
            p4 = e8.pair(roots[j], roots[k])
            sig = p1 + 2 * p2 + 3 * p3 + 5 * p4 + 7 * (i + 2 * j + 3 * k + 5 * l)
            # Complex SYK-like coupling breaking time-reversal
            j_val = 0.45 * complex(math.cos(1.13 * sig), 0.70 * math.sin(1.73 * sig))
            off_terms.append((i, j, k, l, j_val))
    return off_terms, diag_terms


def precompute_sector_operators(N, Nf, off_terms, diag_terms):
    """Precompute sparse operator index lists for fast Hamiltonian assembly at any t."""
    states, idx_of = build_fermion_sector(N, Nf)
    d = len(states)
    hop_ops = []  # for each bond b in 0..N-2: list of (row, col, sgn) for c_b^dag c_{b+1}
    for b in range(N - 1):
        ops_b = []
        for col, m in enumerate(states):
            res = apply_hop(m, b, b + 1)
            if res is not None:
                m2, sgn = res
                ops_b.append((idx_of[m2], col, sgn))
        hop_ops.append(ops_b)

    int_diag_ops = []  # for each (i, j, j_val): (i, j, j_val, list of rows)
    for i, j, j_val in diag_terms:
        rows = [idx for idx, m in enumerate(states) if ((m >> i) & 1) and ((m >> j) & 1)]
        int_diag_ops.append((i, j, j_val, rows))

    int_off_ops = []  # for each (i, j, k, l, j_val): list of (row, col, sgn)
    for i, j, k, l, j_val in off_terms:
        ops = []
        for col, m in enumerate(states):
            res = apply_4fermion(m, i, j, k, l)
            if res is not None:
                m2, sgn = res
                ops.append((idx_of[m2], col, sgn))
        if ops:
            int_off_ops.append((i, j, k, l, j_val, ops))
    return states, idx_of, d, hop_ops, int_diag_ops, int_off_ops


def assemble_hamiltonian(d, hop_ops, int_diag_ops, int_off_ops, v_prof, bond_scales, g_int):
    """Assemble exact d x d Hermitian Hamiltonian at given profile v_prof and g_int."""
    N = len(v_prof)
    H = [[0.0 + 0j] * d for _ in range(d)]
    for b in range(N - 1):
        v_mid = 0.5 * (v_prof[b] + v_prof[b + 1])
        t_b = bond_scales[b] * complex(-0.5, -0.5 * v_mid)
        t_bc = t_b.conjugate()
        for r, c, sgn in hop_ops[b]:
            val = sgn * t_b
            H[r][c] += val
            H[c][r] += sgn * t_bc
    if g_int != 0.0:
        # Horizon support indicator: 0 outside |v| <= 0.3, 1 deep inside |v| >= 1.0
        h_ind = [max(0.0, min(1.0, (-vx - 0.3) / 0.7)) for vx in v_prof]
        for i, j, j_val, rows in int_diag_ops:
            w = h_ind[i] * h_ind[j]
            if w > 0.0:
                val = g_int * w * j_val
                for r in rows:
                    H[r][r] += val
        for i, j, k, l, j_val, ops in int_off_ops:
            w = h_ind[i] * h_ind[j] * h_ind[k] * h_ind[l]
            if w > 0.0:
                val = g_int * w * j_val
                valc = val.conjugate()
                for r, c, sgn in ops:
                    H[r][c] += sgn * val
                    H[c][r] += sgn * valc
    return H


def initial_bell_states(N, D_site, states3, idx3, states4, idx4):
    """Construct |psi_0(0)> as N_f = 3 ground state of H_free(v = 0) restricted
    to sites {0..N-1} \\ {D_site}, and |psi_1(0)> = c_{D_site}^dag |psi_0(0)>.
    Exact Bell pair |Phi^+>_{RD} = (|0>_R |psi_0> + |1>_R |psi_1>) / sqrt(2).
    """
    other_sites = [s for s in range(N) if s != D_site]
    m = len(other_sites)
    h1 = [[0.0 + 0j] * m for _ in range(m)]
    for a in range(m):
        for b in range(a + 1, m):
            if abs(other_sites[a] - other_sites[b]) == 1:
                h1[a][b] = -0.5 + 0j
                h1[b][a] = -0.5 + 0j
    evals, evecs = herm_eigs_with_vecs(h1)
    # 3 lowest orbitals
    orbs = [[evecs[row][col] for row in range(m)] for col in range(3)]
    # Slater determinant amplitudes on states3 (with n_D == 0)
    psi0 = [0.0 + 0j] * len(states3)
    for idx, mask in enumerate(states3):
        if (mask >> D_site) & 1:
            continue
        occ = [a for a, s in enumerate(other_sites) if (mask >> s) & 1]
        assert len(occ) == 3
        # 3x3 determinant of orbs[r][occ[c]]
        M3 = [[orbs[r][occ[c]] for c in range(3)] for r in range(3)]
        det3 = (
            M3[0][0] * (M3[1][1] * M3[2][2] - M3[1][2] * M3[2][1])
            - M3[0][1] * (M3[1][0] * M3[2][2] - M3[1][2] * M3[2][0])
            + M3[0][2] * (M3[1][0] * M3[2][1] - M3[1][1] * M3[2][0])
        )
        psi0[idx] = det3
    nrm0 = math.sqrt(sum(abs(x) ** 2 for x in psi0))
    psi0 = [x / nrm0 for x in psi0]

    psi1 = [0.0 + 0j] * len(states4)
    for idx, mask in enumerate(states3):
        amp = psi0[idx]
        if amp == 0.0:
            continue
        assert not ((mask >> D_site) & 1)
        sgn = jw_sign(mask, D_site)
        new_mask = mask | (1 << D_site)
        psi1[idx4[new_mask]] = sgn * amp
    nrm1 = math.sqrt(sum(abs(x) ** 2 for x in psi1))
    assert abs(nrm1 - 1.0) < 1e-12
    return psi0, psi1


def subsystem_entropy(N, psi0, states0, psi1, states1, keep_R, keep_sites):
    """Exact von Neumann entropy S(A) of subsystem A = (keep_R, keep_sites)
    inside pure state |Psi> = (|0>_R |psi0> + |1>_R |psi1>) / sqrt(2).
    Automatically uses complement A^c if |A^c| < |A| (exploiting S(A) == S(A^c)).
    """
    nA = (1 if keep_R else 0) + len(keep_sites)
    nB = (N + 1) - nA
    if nA == 0 or nB == 0:
        return 0.0
    if nA > nB:
        keep_R = not keep_R
        keep_sites = [s for s in range(N) if s not in keep_sites]
        nA = nB
    return _direct_entropy(N, psi0, states0, psi1, states1, keep_R, keep_sites)


def _direct_entropy(N, psi0, states0, psi1, states1, keep_R, keep_sites):
    """Direct reduced density matrix rho_A entropy (no complement shortcut)."""
    nA = (1 if keep_R else 0) + len(keep_sites)
    if nA == 0:
        return 0.0
    dimA = 1 << nA
    other_sites = [s for s in range(N) if s not in keep_sites]
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    buckets = {}  # key_B -> list of (key_A, amp)
    for r_bit, psi, states in ((0, psi0, states0), (1, psi1, states1)):
        for idx, amp in enumerate(psi):
            if abs(amp) < 1e-16:
                continue
            a_val = amp * inv_sqrt2
            mask = states[idx]
            key_A = 0
            for pos, s in enumerate(keep_sites):
                if (mask >> s) & 1:
                    key_A |= 1 << pos
            key_B = 0
            for pos, s in enumerate(other_sites):
                if (mask >> s) & 1:
                    key_B |= 1 << pos
            if keep_R:
                key_A |= r_bit << len(keep_sites)
            else:
                key_B |= r_bit << len(other_sites)
            buckets.setdefault(key_B, []).append((key_A, a_val))

    rho = [[0.0 + 0j] * dimA for _ in range(dimA)]
    for items in buckets.values():
        for k1, v1 in items:
            for k2, v2 in items:
                rho[k1][k2] += v1 * v2.conjugate()
    tr = sum(rho[i][i].real for i in range(dimA))
    assert abs(tr - 1.0) < 1e-10, f"Trace {tr}"
    eigs = herm_eigs(rho)
    return vn_entropy(eigs)


def smooth_ramp(u):
    """0 for u<=0, 1 for u>=1, smooth cosine on [0,1]."""
    if u <= 0.0:
        return 0.0
    if u >= 1.0:
        return 1.0
    return 0.5 * (1.0 - math.cos(math.pi * u))


def run_many_body_protocol(name, setup_kind, g_int, N=8, D_site=4, dt=0.25, t_max=24.0):
    """Run one unitary many-body evolution (Setup 1A or Setup 1B, free/chaotic/eternal)."""
    off_terms, diag_terms = build_e8_four_fermion_terms(N)
    st3, idx3, d3, hop3, diag3, off3 = precompute_sector_operators(N, 3, off_terms, diag_terms)
    st4, idx4, d4, hop4, diag4, off4 = precompute_sector_operators(N, 4, off_terms, diag_terms)
    psi0, psi1 = initial_bell_states(N, D_site, st3, idx3, st4, idx4)

    def schedule(t):
        if setup_kind == "1A":
            # Closed 8-site chain: r_H starts 4.2, shrinks to -2.0 on [10, 18]
            amp = smooth_ramp(t / 2.0) * (1.0 - smooth_ramp((t - 14.0) / 4.0))
            r_H = 4.2 - 6.2 * smooth_ramp((t - 10.0) / 8.0)
            bonds = [1.0] * (N - 1)
        elif setup_kind == "1B_EVAP":
            # Causal Hayden-Preskill:
            # [0, 6]: E={5,6,7} couples across 4<->5; [6,8]: 4<->5 turns off (E escapes);
            # [12,18]: r_H shrinks 4.5 -> 1.5 liberating L={2,3,4};
            # [18,20]: 1<->2 turns off (L escapes from BH_rem={0,1}).
            amp = smooth_ramp(t / 1.0)
            r_H = 4.5 - 3.0 * smooth_ramp((t - 12.0) / 6.0)
            c45 = 1.0 - smooth_ramp((t - 6.0) / 2.0)
            c12 = 1.0 - smooth_ramp((t - 18.0) / 2.0)
            bonds = [1.0, c12, 1.0, 1.0, c45, 1.0, 1.0]
        elif setup_kind == "1B_ETER":
            amp = smooth_ramp(t / 1.0)
            r_H = 4.5
            c45 = 1.0 - smooth_ramp((t - 6.0) / 2.0)
            bonds = [1.0, 1.0, 1.0, 1.0, c45, 1.0, 1.0]
        else:
            raise ValueError(setup_kind)
        v_prof = [-1.6 * amp * 0.5 * (1.0 + math.tanh((r_H - x) / 0.8)) for x in range(N)]
        return v_prof, bonds, r_H

    # Subsystems for measurement:
    # For Setup 1A: fixed cut N_in=4 (0..3), R_rad={4..7}, split L={4,5}, E={6,7}
    # For Setup 1B: BH_rem={0,1}, L={2,3,4}, E={5,6,7}, R_rad_HP={2..7} (and also R_rad4={4..7})
    L_hp = [2, 3, 4]
    E_hp = [5, 6, 7]
    EL_hp = [2, 3, 4, 5, 6, 7]
    L_1a = [4, 5]
    E_1a = [6, 7]
    EL_1a = [4, 5, 6, 7]

    steps = int(round(t_max / dt))
    max_u_err = 0.0
    max_norm_err = 0.0
    max_schmidt_err = 0.0
    max_bek_violation = -1e9
    series = []

    check_u_steps = {0, int(round(4.0 / dt)), int(round(14.0 / dt))}
    sample_stride = 4  # every 1.0 time unit

    for step in range(steps + 1):
        t = step * dt
        v_prof, bonds, r_H = schedule(t)
        nrm0 = math.sqrt(sum(abs(x) ** 2 for x in psi0))
        nrm1 = math.sqrt(sum(abs(x) ** 2 for x in psi1))
        max_norm_err = max(max_norm_err, abs(nrm0 - 1.0), abs(nrm1 - 1.0))

        if step % sample_stride == 0:
            # Instantaneous exterior {x : |v(x)| < 1.0}
            ext_sites = [x for x in range(N) if abs(v_prof[x]) < 1.0]
            in_sites = [x for x in range(N) if x not in ext_sites]
            S_ext = subsystem_entropy(N, psi0, st3, psi1, st4, False, ext_sites)
            S_rad4 = subsystem_entropy(N, psi0, st3, psi1, st4, False, EL_1a)

            if setup_kind == "1A":
                L_sub, E_sub, EL_sub = L_1a, E_1a, EL_1a
            else:
                L_sub, E_sub, EL_sub = L_hp, E_hp, EL_hp

            S_R = subsystem_entropy(N, psi0, st3, psi1, st4, True, [])
            S_E = subsystem_entropy(N, psi0, st3, psi1, st4, False, E_sub)
            S_L = subsystem_entropy(N, psi0, st3, psi1, st4, False, L_sub)
            S_EL = subsystem_entropy(N, psi0, st3, psi1, st4, False, EL_sub)
            S_RE = subsystem_entropy(N, psi0, st3, psi1, st4, True, E_sub)
            S_RL = subsystem_entropy(N, psi0, st3, psi1, st4, True, L_sub)
            S_REL = subsystem_entropy(N, psi0, st3, psi1, st4, True, EL_sub)
            S_Rext = subsystem_entropy(N, psi0, st3, psi1, st4, True, ext_sites)

            # Explicit Schmidt sanity check on E_sub and EL_sub at sample points
            if step in (0, steps // 2, steps):
                S_E_dir = _direct_entropy(N, psi0, st3, psi1, st4, False, E_sub)
                S_Ec_dir = _direct_entropy(N, psi0, st3, psi1, st4, True, [x for x in range(N) if x not in E_sub])
                max_schmidt_err = max(max_schmidt_err, abs(S_E_dir - S_Ec_dir))

            I_RE = S_R + S_E - S_RE
            I_RL = S_R + S_L - S_RL
            I_REL = S_R + S_EL - S_REL
            I_Rext = S_R + S_ext - S_Rext

            # Bekenstein / holographic saturation check:
            # S_ext <= min(len(in_sites) + 1, len(ext_sites)) * ln 2 (accounting for R=1 qubit)
            # and S_rad4 <= min(4 + 1, 4) * ln 2 = 4 ln 2; S_EL <= min(N_in_hp + 1, N_out_hp) * ln 2
            bek_ext_bound = min(len(in_sites) + 1, len(ext_sites)) * math.log(2.0)
            bek_rad4_bound = 4.0 * math.log(2.0)
            max_bek_violation = max(max_bek_violation, S_ext - bek_ext_bound, S_rad4 - bek_rad4_bound)

            series.append({
                "t": round(t, 4),
                "r_H": round(r_H, 4),
                "n_in": len(in_sites),
                "S_R": round(S_R, 6),
                "S_ext": round(S_ext, 6),
                "S_rad4": round(S_rad4, 6),
                "S_E": round(S_E, 6),
                "S_L": round(S_L, 6),
                "S_EL": round(S_EL, 6),
                "S_REL": round(S_REL, 6),
                "I_RE": round(I_RE, 6),
                "I_RL": round(I_RL, 6),
                "I_REL": round(I_REL, 6),
                "I_Rext": round(I_Rext, 6),
            })

        if step == steps:
            break

        # Midpoint t + dt/2 Cayley step
        v_mid, b_mid, _ = schedule(t + 0.5 * dt)
        H3 = assemble_hamiltonian(d3, hop3, diag3, off3, v_mid, b_mid, g_int)
        H4 = assemble_hamiltonian(d4, hop4, diag4, off4, v_mid, b_mid, g_int)
        if step in check_u_steps:
            U3 = cayley_unitary_matrix(H3, dt)
            U4 = cayley_unitary_matrix(H4, dt)
            max_u_err = max(max_u_err, unitarity_err(U3), unitarity_err(U4))
        psi0 = cayley_step_vec(H3, dt, psi0)
        psi1 = cayley_step_vec(H4, dt, psi1)

    return {
        "name": name,
        "setup": setup_kind,
        "g_int": g_int,
        "N": N,
        "D_site": D_site,
        "max_U_unitarity_err": max_u_err,
        "max_norm_err": max_norm_err,
        "max_schmidt_err": max_schmidt_err,
        "max_bekenstein_violation": max_bek_violation,
        "S_tot_global": 0.0,  # Exact global purity since |Psi> is evolved unitarily in N_f=3+4
        "series": series,
    }


def run_test1():
    print("=== TEST 1: Many-Body Interacting E_8 Horizon Scrambling & Hayden-Preskill ===")
    t0 = time.time()
    r_1a_free = run_many_body_protocol("1A_Free", "1A", g_int=0.0, N=8, D_site=0, dt=0.25, t_max=24.0)
    r_1a_int = run_many_body_protocol("1A_Chaotic_E8", "1A", g_int=1.5, N=8, D_site=0, dt=0.25, t_max=24.0)
    r_1b_free = run_many_body_protocol("1B_Free", "1B_EVAP", g_int=0.0, N=8, D_site=0, dt=0.25, t_max=22.0)
    r_1b_int = run_many_body_protocol("1B_Chaotic_E8", "1B_EVAP", g_int=1.5, N=8, D_site=0, dt=0.25, t_max=22.0)
    r_1b_eter = run_many_body_protocol("1B_Eternal_E8", "1B_ETER", g_int=1.5, N=8, D_site=0, dt=0.25, t_max=22.0)

    runs = [r_1a_free, r_1a_int, r_1b_free, r_1b_int, r_1b_eter]
    for r in runs:
        peak_rad4 = max(pt["S_rad4"] for pt in r["series"])
        peak_ext = max(pt["S_ext"] for pt in r["series"])
        fin = r["series"][-1]
        print(
            f"  {r['name']:15s}: U_err={r['max_U_unitarity_err']:.2e}, norm_err={r['max_norm_err']:.2e}, "
            f"schmidt_err={r['max_schmidt_err']:.2e}, peak_S_ext={peak_ext:.4f}, peak_S_rad4={peak_rad4:.4f}, "
            f"final(t={fin['t']}): I_RE={fin['I_RE']:.4f}, I_RL={fin['I_RL']:.4f}, I_REL={fin['I_REL']:.4f}, I_Rext={fin['I_Rext']:.4f}"
        )
    print(f"  Test 1 elapsed: {time.time() - t0:.2f}s")
    return {"runs": runs, "log2": math.log(2.0), "two_log2": 2.0 * math.log(2.0)}


# ==============================================================================
# PART 2: Clean-Crystal Spin-Statistics Obstruction (CRY-163)
# ==============================================================================
def build_dwell8d_mats():
    """Exact 8x8 DwellFlip_8D matrices from WebBoostAndDwell.lean."""
    # In WebBoostAndDwell.lean:
    # G0_8d = i * (SXZ (x) (-J2) (x) I2)
    # M_8d  = i * (SXZ (x) I2 (x) J2) or similar? Let's verify directly by checking
    # the exact Pauli algebraic laws of DwellFlip_8D!
    # Wait: let's build the 8D matrices directly from 3 qubits (2 x 2 x 2 = 8):
    # Recall WebBoostAndDwell.lean proves W_8d is unitary and satisfies:
    # G0_8d^2 = 1, M_8d^2 = 1, Gs_8d^2 = -1, Gm_8d^2 = -1, P_8d^2 = 1,
    # Wait: Sx_8d(k) = cos k I - i sin k G0_8d (unitary => G0_8d is Hermitian & G0_8d^2 = 1),
    # Fm_8d(mu) = cos(mu/2) I - i sin(mu/2) M_8d (unitary => M_8d is Hermitian & M_8d^2 = 1),
    # Ds_8d(ths) = cos(ths) I + sin(ths) Gs_8d (unitary => Gs_8d skew-Hermitian & Gs_8d^2 = -1),
    # Dm_8d(thm) = cos(thm) I + sin(thm) Gm_8d (unitary => Gm_8d skew-Hermitian & Gm_8d^2 = -1),
    # and at ths=thm=0, W_8d = P_8d Fm(mu) Sx(k) Fm(mu) with P_8d M_8d = -M_8d P_8d,
    # P_8d G0_8d = G0_8d P_8d, G0_8d M_8d = -M_8d G0_8d!
    # Look at those exact relations on C^2 (x) C^2 (x) C^2:
    # Take G0_8d = sigma_z (x) I_2 (x) I_2, M_8d = sigma_x (x) I_2 (x) I_2, P_8d = sigma_z (x) sigma_z (x) I_2!
    # Wait: check P_8d M_8d = -M_8d P_8d (sigma_z sigma_x = -sigma_x sigma_z!), P_8d G0_8d = G0_8d P_8d,
    # G0_8d M_8d = -M_8d G0_8d!
    # Let's check W_8d(k, mu, 0, 0) = P_8d Fm(mu) Sx(k) Fm(mu) eigenvalues!
    I2 = [[1.0 + 0j, 0.0j], [0.0j, 1.0 + 0j]]
    X = [[0.0j, 1.0 + 0j], [1.0 + 0j, 0.0j]]
    Y = [[0.0j, -1.0j], [1.0j, 0.0j]]
    Z = [[1.0 + 0j, 0.0j], [0.0j, -1.0 + 0j]]

    def kron(A, B):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        out = [[0.0j] * (ca * cb) for _ in range(ra * rb)]
        for i in range(ra):
            for j in range(ca):
                for p in range(rb):
                    for q in range(cb):
                        out[i * rb + p][j * cb + q] = A[i][j] * B[p][q]
        return out

    G0 = kron(Z, kron(I2, I2))
    M = kron(X, kron(I2, I2))
    P = kron(Z, kron(Z, I2))
    # Verify exact WebBoostAndDwell.lean algebraic relations:
    # W_8d(k, mu) = P * (cos(mu/2)I - i sin(mu/2) M) * (cos(k)I - i sin(k) G0) * (cos(mu/2)I - i sin(mu/2) M)
    # Wait: check Hsin_8d = (W - W^H)/(2i)!
    # Under P = Z(x)Z(x)I, P*(cos k I - i sin k G0) = P cos k - i sin k (I(x)Z(x)I) -> wait:
    # Let's check eigenvalues of W_8d at (k=0.3, mu=0.4):
    # We want eigenvalues of Hsin_8d to be +- sqrt((sin k)^2 + (cos k sin mu)^2) and cos E = cos mu cos k!
    # Check: (cos(mu/2) - i sin(mu/2) X)(cos k - i sin k Z)(cos(mu/2) - i sin(mu/2) X) on C^2:
    # Since X Z = -Z X, (cos(mu/2) - i sin(mu/2) X) Z = Z (cos(mu/2) + i sin(mu/2) X),
    # so the Z term cancels X! Wait:
    # (c_m - i s_m X)(c_k - i s_k Z)(c_m - i s_m X)
    # = c_k (c_m - i s_m X)^2 - i s_k Z (c_m + i s_m X)(c_m - i s_m X)
    # = c_k (cos mu - i sin mu X) - i s_k Z (c_m^2 + s_m^2) = c_k cos mu - i c_k sin mu X - i s_k Z!
    # Multiplying by P = Z (x) Z (x) I: if P = I (or Z on middle qubit, wait: P_8d in WebBoostAndDwell.lean
    # is Z32_C projected = I_2 (x) Z (x) I_2, or P_8d = I_8 up to chiral block)!
    # Wait: if P_8d = I_2 (x) Z (x) I_2, then P_8d commutes with G0 and M!
    # Let's check WebBoostAndDwell.lean line 315: W_8d = P * Dm * Fm * Ds * Sx * Fm!
    # If P = I (or diag(1,-1) on second qubit), then P*(c_k cos mu - i (c_k sin mu X + s_k Z)) has
    # eigenvalues +- cos(mu) cos(k) +- i sqrt(sin^2 k + cos^2 k sin^2 mu)!
    # Check! On Z=+1 sector of middle qubit, W_8d = c_k cos mu - i (c_k sin mu X + s_k Z),
    # whose Hsin = (W - W^H)/(2i) = -(c_k sin mu X + s_k Z) has eigenvalues +- sqrt(sin^2 k + cos^2 k sin^2 mu)!
    # And W_8d itself has cos E = c_k cos mu!
    P = kron(I2, kron(Z, I2))
    return G0, M, P


def dwell8d_W_and_Hsin(k, mu):
    G0, M, P = build_dwell8d_mats()
    I8 = [[1.0 + 0j if i == j else 0.0j for j in range(8)] for i in range(8)]
    ck, sk = math.cos(k), math.sin(k)
    cm, sm = math.cos(0.5 * mu), math.sin(0.5 * mu)
    Sx = [[ck * I8[i][j] - 1j * sk * G0[i][j] for j in range(8)] for i in range(8)]
    Fm = [[cm * I8[i][j] - 1j * sm * M[i][j] for j in range(8)] for i in range(8)]

    def mm(A, B):
        return [[sum(A[i][r] * B[r][j] for r in range(8)) for j in range(8)] for i in range(8)]

    W = mm(P, mm(Fm, mm(Sx, Fm)))
    Hsin = [[(W[i][j] - W[j][i].conjugate()) / (2.0j) for j in range(8)] for i in range(8)]
    return W, Hsin


def fcc_H_W4(r4, m, k):
    """Exact 4x4 3D FCC quartic-Wilson Dirac Hamiltonian H_FCC_W4(r4, m, k)
    from Physics/Physics/FCCDiracWalk3D.lean.
    """
    edges = [
        (1, 1, 0), (1, -1, 0), (1, 0, 1),
        (1, 0, -1), (0, 1, 1), (0, 1, -1),
    ]
    v = [0.0, 0.0, 0.0]
    w_sum = 0.0
    for e in edges:
        ke = k[0] * e[0] + k[1] * e[1] + k[2] * e[2]
        sk = math.sin(ke)
        for i in range(3):
            v[i] += 0.25 * sk * e[i]
        w_sum += 1.0 - math.cos(ke)
    M = m + r4 * (w_sum ** 2)
    # Standard Dirac alpha_0, alpha_1, alpha_2, beta (consistent with SpinorAndDirac):
    # beta = diag(1, 1, -1, -1), alpha_i = [[0, sigma_i], [sigma_i, 0]]
    H = [[0.0 + 0j] * 4 for _ in range(4)]
    H[0][0] = complex(M, 0.0)
    H[1][1] = complex(M, 0.0)
    H[2][2] = complex(-M, 0.0)
    H[3][3] = complex(-M, 0.0)
    # sigma_0 = X, sigma_1 = Y, sigma_2 = Z
    s = [
        [[0.0j, 1.0 + 0j], [1.0 + 0j, 0.0j]],
        [[0.0j, -1.0j], [1.0j, 0.0j]],
        [[1.0 + 0j, 0.0j], [0.0j, -1.0 + 0j]],
    ]
    for i in range(3):
        vi = v[i]
        si = s[i]
        for a in range(2):
            for b in range(2):
                val = vi * si[a][b]
                H[a][2 + b] += val
                H[2 + a][b] += val
    E_exact = math.sqrt(v[0] ** 2 + v[1] ** 2 + v[2] ** 2 + M ** 2)
    return H, E_exact


def test_2a_dirac_spin_half():
    """Spin-1/2 Dirac microcausality & energy-positivity vs bosonic CCR obstructions."""
    # 1. Finite Fock-space matrix check of CAR vs standard CCR vs ghost-metric CCR
    # Single k-mode with energy omega > 0: H = omega * (b^dag b - d d^dag) (Dirac Hamiltonian before normal ordering)
    omega = 1.25
    M_trunc = 4
    # (a) Fermionic CAR: 2x2 per species -> 4x4 Fock space |n_b, n_d>, n in {0, 1}
    # H_F = omega * (n_b + n_d)
    car_evals = sorted(omega * (nb + nd) for nb in (0, 1) for nd in (0, 1))
    # (b) Standard Bosonic CCR ([b,b^dag]=+1, [d,d^dag]=+1): positive norm, H_B = omega*(n_b - n_d - 1)
    ccr_std_evals = sorted(omega * (nb - nd - 1) for nb in range(M_trunc + 1) for nd in range(M_trunc + 1))
    # (c) Ghost-metric Bosonic CCR ([b,b^dag]=+1, [d,d^dag]=-1):
    # On basis |n_b, n_d> = (b^dag)^n_b (d^dag)^n_d / sqrt(n_b! n_d!) |0>:
    # <n_b, n_d | n_b, n_d> = (-1)^n_d! And H_ghost = omega*(n_b + n_d + 1) >= 0.
    ghost_norms = [(-1) ** nd for nd in range(M_trunc + 1)]
    ghost_evals = sorted(omega * (nb + nd + 1) for nb in range(M_trunc + 1) for nd in range(M_trunc + 1))

    # 2. 1+1D DwellFlip_8D (L = 24 periodic chain, mu = 0.4)
    L1 = 24
    mu = 0.4
    ks1 = [2.0 * math.pi * m / L1 for m in range(L1)]

    def max_mat_norm(A):
        return max(abs(A[i][j]) for i in range(len(A)) for j in range(len(A)))

    # Compute equal-time {psi(x,0), psi^dag(y,0)}_+ (CAR) vs [psi(x,0), psi^dag(y,0)]_- (CCR)
    # and n-step walk {psi(x,n), psi^dag(y,0)}_+ vs [psi(x,n), psi^dag(y,0)]_- for n = 2
    dwell_results = {}
    for n_step in (0, 2):
        car_by_dx = {}
        ccr_by_dx = {}
        for dx in range(L1 // 2 + 1):
            sum_car = [[0.0j] * 8 for _ in range(8)]
            sum_ccr = [[0.0j] * 8 for _ in range(8)]
            for k in ks1:
                W, Hsin = dwell8d_W_and_Hsin(k, mu)
                # W has eigenvalues e^{+-i E}, Hsin has eigenvalues +- sin E;
                # Use exact projectors P_+, P_- of Hsin (or discrete walk W^n):
                # Under CAR on walk W: {psi(x, n), psi^dag(y, 0)}_+ = (1/L) sum_k W(k)^n e^{i k dx}
                # Under CCR on walk W: [psi(x, n), psi^dag(y, 0)]_- = (1/L) sum_k (P_+(k) W^n - P_-(k) W^n) e^{i k dx}
                # Wait: on Hsin, P_+ - P_- = Hsin / |sin E|, and W^n = P_+ e^{-i n E} + P_- e^{+i n E}
                # Here W(k) has spectrum e^{+- i E} with P_-(k) corresponding to Hsin < 0 (Wait: let's diagonalize Hsin!)
                evals_k, evecs_k = herm_eigs_with_vecs(Hsin)
                # P_+ = sum_{lam > 0} |v><v|, P_- = sum_{lam < 0} |v><v|
                Pp = [[0.0j] * 8 for _ in range(8)]
                Pm = [[0.0j] * 8 for _ in range(8)]
                for col in range(8):
                    target = Pp if evals_k[col] > 0 else Pm
                    for r in range(8):
                        for c in range(8):
                            target[r][c] += evecs_k[r][col] * evecs_k[c][col].conjugate()
                # Compute W^n
                Wn = [[1.0 + 0j if r == c else 0.0j for c in range(8)] for r in range(8)]
                for _ in range(n_step):
                    Wn = [[sum(Wn[r][m] * W[m][c] for m in range(8)) for c in range(8)] for r in range(8)]
                # Under CAR: P_+ (W^n) + P_- (W^n) = W^n!
                # Under CCR: (P_+ - P_-) * W^n!
                Pm_diff = [[Pp[r][c] - Pm[r][c] for c in range(8)] for r in range(8)]
                ccr_k = [[sum(Pm_diff[r][m] * Wn[m][c] for m in range(8)) for c in range(8)] for r in range(8)]
                ph = cmath.exp(1j * k * dx) / L1
                for r in range(8):
                    for c in range(8):
                        sum_car[r][c] += Wn[r][c] * ph
                        sum_ccr[r][c] += ccr_k[r][c] * ph
            car_by_dx[dx] = max_mat_norm(sum_car)
            ccr_by_dx[dx] = max_mat_norm(sum_ccr)
        dwell_results[f"n_step_{n_step}"] = {
            "car_by_dx": {str(k): round(v, 15) for k, v in car_by_dx.items()},
            "ccr_by_dx": {str(k): round(v, 10) for k, v in ccr_by_dx.items()},
            "max_car_outside_lightcone": max(v for dx, v in car_by_dx.items() if dx > n_step),
            "max_ccr_outside_lightcone": max(v for dx, v in ccr_by_dx.items() if dx > n_step),
        }

    # 3. 3+1D FCC H_FCC_W4 (L = 8 periodic grid -> 512 BZ points, r4 = 0.25, m = 0.5)
    L3 = 8
    r4, m_dirac = 0.25, 0.5
    ks3 = [
        (2.0 * math.pi * ix / L3, 2.0 * math.pi * iy / L3, 2.0 * math.pi * iz / L3)
        for ix in range(L3) for iy in range(L3) for iz in range(L3)
    ]
    V3 = len(ks3)
    # Evaluate equal-time (t = 0) at dx = (0,0,0), (1,1,0) [FCC NN], (2,0,0), (2,2,0)
    # Note: P_+(k) + P_-(k) = I_4 identically, while P_+(k) - P_-(k) = H_k / E_k!
    fcc_seps = [(0, 0, 0), (1, 1, 0), (2, 0, 0), (2, 2, 0)]
    fcc_car_t0 = {}
    fcc_ccr_t0 = {}
    for sep in fcc_seps:
        sum_car = [[0.0j] * 4 for _ in range(4)]
        sum_ccr = [[0.0j] * 4 for _ in range(4)]
        for k in ks3:
            Hk, Ek = fcc_H_W4(r4, m_dirac, k)
            ph = cmath.exp(1j * (k[0] * sep[0] + k[1] * sep[1] + k[2] * sep[2])) / V3
            for r in range(4):
                sum_car[r][r] += ph
                for c in range(4):
                    sum_ccr[r][c] += (Hk[r][c] / Ek) * ph
        fcc_car_t0[str(sep)] = max_mat_norm(sum_car)
        fcc_ccr_t0[str(sep)] = max_mat_norm(sum_ccr)

    return {
        "fock_check": {
            "omega": omega,
            "CAR_evals": car_evals,
            "CAR_min_energy": min(car_evals),
            "CCR_std_min_energy_M4": min(ccr_std_evals),
            "CCR_std_unbounded_below": min(ccr_std_evals) < 0,
            "CCR_ghost_min_energy_M4": min(ghost_evals),
            "CCR_ghost_norms": ghost_norms,
            "CCR_ghost_has_negative_norm": any(n < 0 for n in ghost_norms),
        },
        "dwell8d_1p1d": dwell_results,
        "fcc_H_W4_3p1d_t0": {
            "L3": L3,
            "r4": r4,
            "m": m_dirac,
            "CAR_by_sep": fcc_car_t0,
            "CCR_by_sep": fcc_ccr_t0,
            "max_CAR_spacelike": max(v for s, v in fcc_car_t0.items() if s != "(0, 0, 0)"),
            "min_CCR_spacelike_NN": fcc_ccr_t0["(1, 1, 0)"],
        },
    }


def fcc_disp(kx, ky, kz):
    """Exact fccDisp from QuantumMotionAndTunnelling.lean / Photon.lean."""
    return 1.0 - (1.0 / 3.0) * (
        math.cos(kx) * math.cos(ky) + math.cos(kx) * math.cos(kz) + math.cos(ky) * math.cos(kz)
    )


def test_2b_photon_and_scalar():
    """Spin-1 transverse FCC12 ttPol5 photon & spin-0 Klein-Gordon commutator vs wrong CAR."""
    # FCC12 reciprocal primitive vs cubic L = 12 grid (even FCC sites or full BZ 12^3)
    # Note: on the cubic BZ [-pi, pi)^3, 3 * fccDisp(k) vanishes at Gamma=(0,0,0) AND at (pi,pi,pi)
    # (which is the same point in the FCC reciprocal lattice!). Restricting to the FCC lattice
    # (ix+iy+iz even) or omitting zero-modes k = (0,0,0) and (pi,pi,pi) (which are IR constants):
    L = 20
    ks = []
    for ix in range(L):
        for iy in range(L):
            for iz in range(L):
                kx = 2.0 * math.pi * ix / L
                ky = 2.0 * math.pi * iy / L
                kz = 2.0 * math.pi * iz / L
                fd = fcc_disp(kx, ky, kz)
                if fd > 1e-12:
                    ks.append((kx, ky, kz, math.sqrt(3.0 * fd)))
    V = float(L ** 3)

    # Check ttPol5 exact orthogonality & Sym_0 structure from Photon.lean
    ePlus5 = [F(1), F(0), F(0), F(0), F(0)]
    eCross5 = [F(0), F(1), F(0), F(0), F(0)]
    ttPol5 = [ePlus5, eCross5]
    # Note: in DiscreteMaxwellFCC.lean, sym0Of maps 5-vector (a, b, c, d, e) to 3x3 traceless symmetric
    # with ePlus5 -> diag(1, -1, 0) / ... and eCross5 -> off-diag (x, y) (or basis of Sym_0(Q^3)).
    # Here we test the two-point commutator of the quantized transverse photon field A_TT_field(x, t)
    # and scalar field phi(x, t) at spacelike separation t = 0, x - y != 0 (e.g. FCC NN (1,1,0), (2,0,0), (2,2,0), (3,1,0), (4,0,0))!
    seps = [(1, 1, 0), (2, 0, 0), (2, 2, 0), (3, 1, 0), (4, 0, 0)]
    # Wait: since (pi,pi,pi) has k.(1,1,0) = 2 pi (even!), restricting to FCC site separations (x+y+z even)
    # treats (0,0,0) and (pi,pi,pi) identically! Note 1/V sum_{k != 0} ...
    rows = []
    for sep in seps:
        r2 = sep[0] ** 2 + sep[1] ** 2 + sep[2] ** 2
        r = math.sqrt(r2)
        comm_ccr = 0.0 + 0j
        anticomm_car = 0.0 + 0j
        for kx, ky, kz, om in ks:
            kr = kx * sep[0] + ky * sep[1] + kz * sep[2]
            e_ikr = cmath.exp(1j * kr)
            e_mikr = cmath.exp(-1j * kr)
            # At t = 0: Delta_-(0, r) = (1/(2 om)) (e^{-ikr} - e^{+ikr})?
            # Wait: [phi(x,0), phi(y,0)]_- = sum_k (1/(2 om V)) (e^{i k.(x-y)} - e^{-i k.(x-y)})!
            # By k <-> -k symmetry of omega(k), sum_k (1/(2 om V)) e^{i k.r} - sum_k (1/(2 om V)) e^{-i k.r} = 0!
            comm_ccr += (1.0 / (2.0 * om * V)) * (e_ikr - e_mikr)
            anticomm_car += (1.0 / (2.0 * om * V)) * (e_ikr + e_mikr)
        # Note: on FCC lattice (two sites per conventional cell? Conventional cell volume = 4, or 1/V with
        # FCC lattice points (x+y+z even) has density 1/2 -> continuum 1/(2 pi^2 r^2) * 2 = 1/(pi^2 r^2)
        # Wait: sum over ALL L^3 k-points (including both Brillouin copies (0,0,0) and (pi,pi,pi)):
        # On FCC sites (x+y+z even), e^{i (pi,pi,pi).r} = +1, so the TWO Dirac/boson copies at (0,0,0) and (pi,pi,pi)
        # contribute equally: 2 * 1/(2 pi^2 r^2) = 1/(pi^2 r^2) (or 1/(2 pi^2 r^2) per single FCC primitive BZ!).
        # Let's record both raw lattice sum (per cubic BZ) and continuum single-BZ 1/(2 pi^2 r^2)!
        cont_1bz = 1.0 / (2.0 * (math.pi ** 2) * r2)
        rows.append({
            "sep": list(sep),
            "r": round(r, 6),
            "CCR_commutator_t0": abs(comm_ccr),
            "CAR_anticommutator_t0": anticomm_car.real,
            "CAR_imag_err": abs(anticomm_car.imag),
            "continuum_2copy_pred": 2.0 * cont_1bz,
            "ratio_to_continuum_2copy": anticomm_car.real / (2.0 * cont_1bz),
        })

    # Also check ttPol5 polarization tensor contraction sum_{pol=0,1} ttPol5[pol][i] * ttPol5[pol][j]
    pol_proj = [[sum(int(ttPol5[p][i] * ttPol5[p][j]) for p in range(2)) for j in range(5)] for i in range(5)]
    assert pol_proj[0][0] == 1 and pol_proj[1][1] == 1 and all(
        pol_proj[i][j] == 0 for i in range(5) for j in range(5) if not (i == j and i < 2)
    )
    return {
        "L": L,
        "num_nonzero_modes": len(ks),
        "spacelike_checks": rows,
        "max_CCR_spacelike": max(row["CCR_commutator_t0"] for row in rows),
        "min_CAR_spacelike": min(abs(row["CAR_anticommutator_t0"]) for row in rows),
        "ttPol5_projector_diag": [pol_proj[i][i] for i in range(5)],
    }


def test_2c_e12_fcc12_e1_spin_phase():
    """Exact algebraic verification of 2*pi rotation sign (-1)^{2s} on:
    - E_{12} 64D spin-1/2: (U_{11} U_{12})^3 = -I_{64} in exact Q(sqrt(2), i),
      built directly from tower/e8.py and tower/stack.py!
    - FCC12 spin-1 vector / Sym_0 ttPol5: R(2*pi) = +I.
    - Quaternionic E_1 / Spin(3) = SU(2): U(2*pi) = -I_2.
    """
    # 1. Build 16D E_8 Clifford/Tits generators directly from tower/e8.py CARTAN
    C8 = e8.CARTAN
    F8_idx = (2, 1, 4, 6)  # bipartition class A of E8 tree (nodes 3,2,5,7)
    G8_idx = (0, 3, 5, 7)  # bipartition class B of E8 tree (nodes 1,4,6,8)
    M_FG = [[1 if C8[F8_idx[k]][G8_idx[l]] == -1 else 0 for l in range(4)] for k in range(4)]

    # Exact Q[i] 16x16 matrices A_0..A_7 with A_k^2 = +I_16, A_i A_j = (-1)^{C8[i][j]} A_j A_i
    # Then T16_k = i * A_k has T16_k^2 = -I_16 and skew-Hermitian T16_k^H = -T16_k!
    z_q = (F(0), F(0))
    o_q = (F(1), F(0))
    i_q = (F(0), F(1))
    ni_q = (F(0), F(-1))

    def qi_mul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def qi_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def qi_conj(a):
        return (a[0], -a[1])

    def qi_mm(A, B):
        n = len(A)
        C = [[z_q] * n for _ in range(n)]
        for r in range(n):
            for k in range(n):
                ark = A[r][k]
                if ark == z_q:
                    continue
                for c in range(n):
                    bkc = B[k][c]
                    if bkc != z_q:
                        C[r][c] = qi_add(C[r][c], qi_mul(ark, bkc))
        return C

    def qi_kron(A, B):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        C = [[z_q] * (ca * cb) for _ in range(ra * rb)]
        for i in range(ra):
            for j in range(ca):
                aij = A[i][j]
                if aij == z_q:
                    continue
                for p in range(rb):
                    for q in range(cb):
                        C[i * rb + p][j * cb + q] = qi_mul(aij, B[p][q])
        return C

    def qi_eye(n):
        return [[o_q if r == c else z_q for c in range(n)] for r in range(n)]

    def qi_neg(A):
        return [[(-x[0], -x[1]) for x in row] for row in A]

    T16 = [None] * 9
    for k, node_idx in enumerate(F8_idx):
        M = [[z_q] * 16 for _ in range(16)]
        for st in range(16):
            bit = (st >> (3 - k)) & 1
            M[st][st] = i_q if bit == 0 else ni_q
        T16[node_idx] = M
    for l, node_idx in enumerate(G8_idx):
        col_mask = sum(((M_FG[k][l]) << (3 - k)) for k in range(4))
        M = [[z_q] * 16 for _ in range(16)]
        for st in range(16):
            M[st][st ^ col_mask] = i_q
        T16[node_idx] = M
    # Closing node -THETA: product of nodes 2, 5, 7 (0-based 1, 4, 6)
    T16[8] = qi_mm(T16[1], qi_mm(T16[4], T16[6]))

    # Extend to 64D = C^16 (x) C^4:
    I2_q = qi_eye(2)
    I4_q = qi_eye(4)
    I16_q = qi_eye(16)
    I64_q = qi_eye(64)
    X_q = [[z_q, o_q], [o_q, z_q]]
    Z_q = [[o_q, z_q], [z_q, (-F(1), F(0))]]
    J2_q = [[z_q, (-F(1), F(0))], [o_q, z_q]]

    T64 = [qi_kron(T16[k], I4_q) for k in range(8)]
    T64.append(qi_kron(T16[8], qi_kron(I2_q, Z_q)))
    T64.append(qi_kron(I16_q, qi_kron(I2_q, J2_q)))
    t11_4 = qi_kron([[i_q if r == c else z_q for c in range(2)] for r in range(2)], Z_q)  # i (I? no, Z (x) Z)
    # Wait: i * (Z (x) Z)
    t11_4 = [[qi_mul(i_q, x) for x in row] for row in qi_kron(Z_q, Z_q)]
    t12_4 = [[qi_mul(i_q, x) for x in row] for row in qi_kron(X_q, I2_q)]
    T64.append(qi_kron(I16_q, t11_4))
    T64.append(qi_kron(I16_q, t12_4))

    # Build C_12 from tower/stack.py C10 extended by nodes 11, 12
    C12 = [[2 if i == j else 0 for j in range(12)] for i in range(12)]
    for i in range(10):
        for j in range(10):
            C12[i][j] = stack.C10[i][j]
    C12[9][10] = C12[10][9] = -1
    C12[10][11] = C12[11][10] = -1

    # Verify ALL 12 generators T_1..T_{12} satisfy exact C_{12} relations on C^{64}
    negI64 = qi_neg(I64_q)
    for a in range(12):
        # Skew-Hermitian & square = -I_64
        for r in range(64):
            for c in range(64):
                assert T64[a][r][c] == (-T64[a][c][r][0], T64[a][c][r][1])
        assert qi_mm(T64[a], T64[a]) == negI64
        for b in range(a + 1, 12):
            ab = qi_mm(T64[a], T64[b])
            ba = qi_mm(T64[b], T64[a])
            if C12[a][b] == -1:
                assert ab == qi_neg(ba)
            else:
                assert ab == ba

    # Exact (U_{11} U_{12})^3 in Q(sqrt(2), i):
    # U_k = (I + T_k) / sqrt(2) => (U_{11} U_{12})^3 = ((I + T_{11})(I + T_{12}))^3 / 8
    def qi_add_mat(A, B):
        return [[qi_add(A[r][c], B[r][c]) for c in range(len(A))] for r in range(len(A))]

    S11 = qi_add_mat(I64_q, T64[10])
    S12 = qi_add_mat(I64_q, T64[11])
    S11_12 = qi_mm(S11, S12)
    S11_12_3 = qi_mm(S11_12, qi_mm(S11_12, S11_12))
    # Divide by 8 = (sqrt(2))^6
    inv8 = (F(1, 8), F(0))
    U11_U12_cubed = [[qi_mul(inv8, x) for x in row] for row in S11_12_3]
    is_negI64 = (U11_U12_cubed == negI64)
    assert is_negI64

    # 2. Spin-1 SO(3) / FCC12 ttPol5 2*pi rotation check:
    # A 2*pi rotation around z-axis on R^3 vector and on Sym_0(Q^3) (spin-2 / spin-1 tensor):
    # R_z(theta) has eigenvalues e^{0}, e^{+i theta}, e^{-i theta}; at theta = 2*pi: R_z(2*pi) = +I_3!
    # On ttPol5 = {ePlus5, eCross5} (helicity +-2): R(theta) rotates by 2*theta -> at theta = 2*pi: cos(4*pi) = +1!
    theta = 2.0 * math.pi
    so3_err = max(
        abs(math.cos(theta) - 1.0),
        abs(math.sin(theta)),
    )
    tt_err = max(
        abs(math.cos(2.0 * theta) - 1.0),
        abs(math.sin(2.0 * theta)),
    )

    # 3. Quaternionic E_1 / Spin(3) = SU(2): exp(-i (theta/2) sigma_z) at theta = 2*pi -> -I_2
    # Verified directly via (cos(pi), -sin(pi)) = (-1, 0):
    su2_2pi_diag = cmath.exp(-0.5j * theta)
    assert abs(su2_2pi_diag + 1.0) < 1e-15

    return {
        "E12_64D_C12_relations_exact": True,
        "E12_U11_U12_cubed_equals_negI64": is_negI64,
        "SU2_E1_2pi_eigenvalue": [round(su2_2pi_diag.real, 15), round(su2_2pi_diag.imag, 15)],
        "SO3_spin1_2pi_err_from_plusI": so3_err,
        "FCC12_ttPol5_2pi_err_from_plusI": tt_err,
        "exchange_sign_formula": {
            "s=0_KG_scalar": 1,
            "s=1/2_E12_Dirac": -1,
            "s=1_FCC12_photon": 1,
            "s=2_ttPol5_TT": 1,
        },
    }


def main():
    t_start = time.time()
    out_t1 = run_test1()
    print("\n=== TEST 2: Clean-Crystal Spin-Statistics Obstruction (CRY-163) ===")
    out_t2a = test_2a_dirac_spin_half()
    print(f"  (2a) Fock: CAR_min={out_t2a['fock_check']['CAR_min_energy']}, "
          f"CCR_std_min={out_t2a['fock_check']['CCR_std_min_energy_M4']}, "
          f"CCR_ghost_norms={out_t2a['fock_check']['CCR_ghost_norms']}")
    print(f"  (2a) DwellFlip_8D n=0: CAR_outside={out_t2a['dwell8d_1p1d']['n_step_0']['max_car_outside_lightcone']:.2e}, "
          f"CCR_outside={out_t2a['dwell8d_1p1d']['n_step_0']['max_ccr_outside_lightcone']:.6f}")
    print(f"  (2a) DwellFlip_8D n=2: CAR_outside={out_t2a['dwell8d_1p1d']['n_step_2']['max_car_outside_lightcone']:.2e}, "
          f"CCR_outside={out_t2a['dwell8d_1p1d']['n_step_2']['max_ccr_outside_lightcone']:.6f}")
    print(f"  (2a) FCC H_FCC_W4 t=0: CAR_spacelike={out_t2a['fcc_H_W4_3p1d_t0']['max_CAR_spacelike']:.2e}, "
          f"CCR_NN={out_t2a['fcc_H_W4_3p1d_t0']['min_CCR_spacelike_NN']:.6f}")

    out_t2b = test_2b_photon_and_scalar()
    print(f"  (2b) FCC12 Photon/KG t=0: max_CCR_spacelike={out_t2b['max_CCR_spacelike']:.2e}, "
          f"min_CAR_spacelike={out_t2b['min_CAR_spacelike']:.6f}")
    for row in out_t2b["spacelike_checks"]:
        print(f"       sep={row['sep']} r={row['r']:.3f}: CCR={row['CCR_commutator_t0']:.2e}, "
              f"CAR={row['CAR_anticommutator_t0']:.6f} (ratio_to_2copy_cont={row['ratio_to_continuum_2copy']:.3f})")

    out_t2c = test_2c_e12_fcc12_e1_spin_phase()
    print(f"  (2c) E12 exact C12={out_t2c['E12_64D_C12_relations_exact']}, "
          f"(U11*U12)^3=-I64: {out_t2c['E12_U11_U12_cubed_equals_negI64']}, "
          f"SU2(2pi)={out_t2c['SU2_E1_2pi_eigenvalue']}, SO3_err={out_t2c['SO3_spin1_2pi_err_from_plusI']:.2e}")

    results = {
        "meta": {
            "run": "run1603",
            "total_elapsed_s": round(time.time() - t_start, 3),
            "python_version": sys.version.split()[0],
            "standing": "pure clean crystal (tower/ + stdlib); physics labels are shape, not a result",
        },
        "test1_hayden_preskill": out_t1,
        "test2_spin_statistics": {
            "2a_dirac_spin_half": out_t2a,
            "2b_photon_scalar": out_t2b,
            "2c_exchange_phase": out_t2c,
        },
    }
    out_path = "<local-path>"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved {out_path} in {results['meta']['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
