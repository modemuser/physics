"""Two-walker exchange phase from the hop step (hop8) vs the full step (V_L, W16) (run 2278).

Tests what happens when two identical walkers are exchanged by carrying each half-way round
the other about the unique commuting cubic axis C4y (run 2265):
1. Internal half-turn transport U_half = R^2 tensor R^2 and full internal exchange
   E_y = SWAP_int @ U_half across all eigenstates of R_hop (hop8), D_8 (V_L), and D_16 (W16).
2. Real-space BCC link-matrix decomposition H_link(d) and V_link(d) = H_link(d) @ S8 along
   closed loops and semicircle exchange paths in the xz-plane.
3. Momentum-space Wilczek-Zee / Berry holonomy of positive-frequency bands around a circle
   in the q_x-q_z plane (q_y = 0).
4. Explicit separation of computed phases from borrowed spin-statistics / exchange readings,
   plus a proposed (not applied) update text for law_pauli_antisymmetry in physics.config.
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.observer.quantum import walk

ComplexArray = NDArray[np.complex128]
FloatArray = NDArray[np.float64]

_np_block: Any = getattr(np, "block")
_np_diag: Any = getattr(np, "diag")
_np_argsort: Any = getattr(np, "argsort")
_np_argmin: Any = getattr(np, "argmin")
_np_trace: Any = getattr(np, "trace")
_np_norm: Any = getattr(np.linalg, "norm")

_I4: FloatArray = np.asarray(walk.I4, dtype=np.float64)
_Z4: FloatArray = np.asarray(walk.Z4, dtype=np.float64)
_REV: FloatArray = np.asarray(walk.Rev, dtype=np.float64)
_S8: FloatArray = np.asarray(walk.S8, dtype=np.float64)
_T1: FloatArray = np.asarray(walk.T1(), dtype=np.float64)
_L_GENS: tuple[FloatArray, ...] = tuple(np.asarray(g, dtype=np.float64) for g in walk.L)
_R_GENS: tuple[FloatArray, ...] = tuple(np.asarray(g, dtype=np.float64) for g in walk.R)


def hop8_step(q: FloatArray) -> FloatArray:
    """8x8 hop step without S8 in half-lattice momentum q = k/2."""
    c = np.cos(q)
    s = np.sin(q)
    f_mats = [c[a] * _I4 - s[a] * _L_GENS[a] for a in range(3)]
    a_blk = f_mats[2] @ f_mats[1] @ f_mats[0]
    b_blk = f_mats[0] @ f_mats[1] @ f_mats[2]
    return np.asarray(_REV @ _np_block([[a_blk, _Z4], [_Z4, b_blk]]), dtype=np.float64)


def vl_step(q: FloatArray) -> FloatArray:
    """8x8 full tick V_L(2q) = hop8(q) @ S8."""
    return hop8_step(q) @ _S8


def w16_step(q: FloatArray, m: float = 0.5) -> FloatArray:
    """16x16 real orthogonal massive two-chirality step walk.mass_tick(2q, m)."""
    return np.asarray(walk.mass_tick(2.0 * q, m), dtype=np.float64)


def commuting_c4y_operators() -> dict[str, FloatArray]:
    """Closed-form C4y intertwiners R_hop (hop8), D_8 (V_L), and D_16 (W16)."""
    u_l = (_I4 + _L_GENS[1]) / math.sqrt(2.0)
    v_r = (_I4 - _R_GENS[0]) / math.sqrt(2.0)
    z8 = np.zeros((8, 8), dtype=np.float64)
    r_hop = np.asarray(_REV @ _np_block([[u_l, _Z4], [_Z4, u_l]]), dtype=np.float64)
    d_8 = np.asarray(_REV @ _np_block([[u_l @ v_r, _Z4], [_Z4, u_l @ v_r]]), dtype=np.float64)
    d_16 = np.asarray(_np_block([[d_8, z8], [z8, _T1 @ d_8 @ _T1.T]]), dtype=np.float64)
    return {"R_hop": r_hop, "D_8": d_8, "D_16": d_16}


def _swap_matrix(dim: int) -> ComplexArray:
    mat = np.zeros((dim * dim, dim * dim), dtype=np.complex128)
    for i in range(dim):
        for j in range(dim):
            mat[j * dim + i, i * dim + j] = 1.0
    return mat


def _unitary_eigenmodes(mat: FloatArray) -> tuple[FloatArray, ComplexArray]:
    """Diagonalize a real orthogonal matrix via skew/symmetric combo into orthonormal eigenvectors."""
    I = alphabet.i()  # the chronon's i
    h1 = 0.5 * (mat + mat.T)
    h2 = 0.5 * (mat - mat.T) / I
    _, vecs = np.linalg.eigh(h1 + 0.37 * h2)
    evals = _np_diag(vecs.conj().T @ mat @ vecs)
    angles = np.angle(evals)
    order = _np_argsort(angles)
    return np.asarray(angles[order] / alphabet.half_turn(), dtype=np.float64), np.asarray(vecs[:, order], dtype=np.complex128)


def half_turn_exchange_audit() -> dict[str, Any]:
    """Compute U_half = R^2 tensor R^2 and E_y = SWAP_int @ U_half on hop8, V_L, and W16."""
    ops = commuting_c4y_operators()
    rot_y = np.array([[0.0, 0.0, 1.0], [0.0, 1.0, 0.0], [-1.0, 0.0, 0.0]], dtype=np.float64)
    q_test = np.array([0.23, -0.41, 0.19], dtype=np.float64)
    q_rot = rot_y @ q_test

    r_hop = ops["R_hop"]
    d_8 = ops["D_8"]
    d_16 = ops["D_16"]

    comm_errs = {
        "hop8": float(np.max(np.abs(r_hop @ hop8_step(q_test) @ r_hop.T - hop8_step(q_rot)))),
        "V_L": float(np.max(np.abs(d_8 @ vl_step(q_test) @ d_8.T - vl_step(q_rot)))),
        "W16": float(np.max(np.abs(d_16 @ w16_step(q_test) @ d_16.T - w16_step(q_rot)))),
    }

    I = alphabet.i()  # the chronon's i

    def _analyze(name: str, r_op: FloatArray) -> dict[str, Any]:
        dim = r_op.shape[0]
        r2 = r_op @ r_op
        r4 = r2 @ r2
        ang_pi, vecs = _unitary_eigenmodes(r_op)
        u_half = np.kron(r2, r2)
        swap_op = _swap_matrix(dim)
        e_y = swap_op @ u_half

        same_phases: list[float] = []
        same_imag: list[float] = []
        pair_matrix = np.zeros((dim, dim), dtype=np.float64)
        for i in range(dim):
            vi = vecs[:, i]
            for j in range(dim):
                vj = vecs[:, j]
                vij = np.kron(vi, vj)
                val = complex(np.vdot(vij, u_half @ vij))
                pair_matrix[i, j] = val.real
                if i == j:
                    same_phases.append(round(float(val.real), 12))
                    same_imag.append(abs(float(val.imag)))

        # Eigenvalues of full exchange E_y = SWAP_int @ (R^2 tensor R^2)
        ev_ey = np.linalg.eigvals(e_y)
        n_minus = int(np.sum(ev_ey.real < -0.5))
        n_plus = int(np.sum(ev_ey.real > 0.5))
        ey_max_imag = float(np.max(np.abs(ev_ey.imag)))

        # Also check symmetric vs antisymmetric subspaces on hop8 / V_L / W16
        # Note: R^2 eigenvalues (+i, -i for hop8; +1, -1 for V_L/W16)
        r2_diag = _np_diag(vecs.conj().T @ r2 @ vecs)
        return {
            "name": name,
            "dim": dim,
            "R4_sign_vs_I": "+1" if float(np.max(np.abs(r4 - np.eye(dim)))) < 1e-12 else "-1",
            "R4_err": min(
                float(np.max(np.abs(r4 - np.eye(dim)))),
                float(np.max(np.abs(r4 + np.eye(dim)))),
            ),
            "R_eigenphases_over_pi": [round(float(x), 6) for x in ang_pi],
            "R2_eigenvalues": [round(z.real, 6) + I * round(z.imag, 6) for z in r2_diag],
            "same_state_U_half_min": float(min(same_phases)),
            "same_state_U_half_max": float(max(same_phases)),
            "same_state_U_half_max_imag": float(max(same_imag)),
            "pair_U_half_distinct_real": sorted({round(float(x), 6) for x in pair_matrix.ravel()}),
            "E_y_minus1_count": n_minus,
            "E_y_plus1_count": n_plus,
            "E_y_max_imag": ey_max_imag,
        }

    hop_res = _analyze("hop8", r_hop)
    vl_res = _analyze("V_L", d_8)
    w16_res = _analyze("W16", d_16)
    # Strip complex objects from JSON-ready summary while keeping exact strings
    for d in (hop_res, vl_res, w16_res):
        d["R2_eigenvalues"] = [f"{z.real:+.0f}{z.imag:+.0f}j" for z in d["R2_eigenvalues"]]

    return {
        "comm_errs": comm_errs,
        "hop8": hop_res,
        "V_L": vl_res,
        "W16": w16_res,
    }


def link_matrices_bcc() -> dict[tuple[int, int, int], tuple[ComplexArray, ComplexArray]]:
    """Return {(sx, sy, sz): (H_link, V_link)} such that hop8(q) = sum e^{i q.d} H_link(d)."""
    I = alphabet.i()  # the chronon's i
    proj: dict[tuple[int, int], ComplexArray] = {}
    for a in range(3):
        for sgn in (-1, 1):
            proj[(a, sgn)] = 0.5 * (_I4 + I * float(sgn) * _L_GENS[a])

    z4c = np.zeros((4, 4), dtype=np.complex128)
    revc = _REV.astype(np.complex128)
    s8c = _S8.astype(np.complex128)
    out: dict[tuple[int, int, int], tuple[ComplexArray, ComplexArray]] = {}
    for sx in (-1, 1):
        for sy in (-1, 1):
            for sz in (-1, 1):
                a_d = proj[(2, sz)] @ proj[(1, sy)] @ proj[(0, sx)]
                b_d = proj[(0, sx)] @ proj[(1, sy)] @ proj[(2, sz)]
                h_d = np.asarray(revc @ _np_block([[a_d, z4c], [z4c, b_d]]), dtype=np.complex128)
                v_d = h_d @ s8c
                out[(sx, sy, sz)] = (h_d, v_d)
    return out


def real_space_loop_audit() -> dict[str, Any]:
    """Check Fourier reconstruction and closed/semicircle BCC link-product operators; phases in half turns."""
    I = alphabet.i()  # the chronon's i
    links = link_matrices_bcc()
    half = alphabet.half_turn()
    q_test = np.array([0.31, -0.17, 0.44], dtype=np.float64)
    rec_hop = np.zeros((8, 8), dtype=np.complex128)
    rec_vl = np.zeros((8, 8), dtype=np.complex128)
    for d, (h_d, v_d) in links.items():
        phase = np.exp(I * (d[0] * q_test[0] + d[1] * q_test[1] + d[2] * q_test[2]))
        rec_hop += phase * h_d
        rec_vl += phase * v_d
    recon_err_hop = float(np.max(np.abs(rec_hop - hop8_step(q_test))))
    recon_err_vl = float(np.max(np.abs(rec_vl - vl_step(q_test))))

    # 4-step closed xz-plane loop winding around y-axis (sum of steps = (0, 0, 0)):
    # (+1,+1,+1) -> (-1,-1,+1) -> (-1,+1,-1) -> (+1,-1,-1)
    loop_4 = ((1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, -1, -1))
    # 8-step closed xz-plane square loop around y-axis (sum = (0, 0, 0)):
    loop_8 = (
        (1, 1, 1), (1, -1, 1),
        (-1, 1, 1), (-1, -1, 1),
        (-1, 1, -1), (-1, -1, -1),
        (1, 1, -1), (1, -1, -1),
    )

    def _prod(path: tuple[tuple[int, int, int], ...], use_s8: bool) -> dict[str, Any]:
        mat = np.eye(8, dtype=np.complex128)
        for d in path:
            h_d, v_d = links[d]
            mat = (v_d if use_s8 else h_d) @ mat
        tr = complex(_np_trace(mat))
        norm = float(_np_norm(mat))
        evs = np.linalg.eigvals(mat)
        nz_evs = [z for z in evs if abs(z) > 1e-10]
        return {
            "norm": norm,
            "trace_abs": abs(tr),
            "trace_phase_over_pi": float(np.angle(tr) / half) if abs(tr) > 1e-12 else None,
            "nonzero_eig_count": len(nz_evs),
            "nonzero_eig_mags": [round(float(abs(z)), 8) for z in nz_evs],
            "nonzero_eig_phases_over_pi": [round(float(np.angle(z) / half), 6) for z in nz_evs],
        }

    # Also test two-walker semicircle exchange on links:
    # walker 1: (+1,+1,+1) then (-1,-1,+1) (net dx=0, dy=0, dz=+2), vs (-1,+1,-1) then (+1,-1,-1)
    semi_1 = ((1, 1, 1), (-1, -1, 1))
    semi_2 = ((-1, 1, -1), (1, -1, -1))
    m1_hop = links[semi_1[1]][0] @ links[semi_1[0]][0]
    m2_hop = links[semi_2[1]][0] @ links[semi_2[0]][0]
    m1_vl = links[semi_1[1]][1] @ links[semi_1[0]][1]
    m2_vl = links[semi_2[1]][1] @ links[semi_2[0]][1]

    return {
        "fourier_recon_err_hop8": recon_err_hop,
        "fourier_recon_err_vl": recon_err_vl,
        "loop_4_hop8": _prod(loop_4, False),
        "loop_4_vl": _prod(loop_4, True),
        "loop_8_hop8": _prod(loop_8, False),
        "loop_8_vl": _prod(loop_8, True),
        "semicircle_hop8_norm": float(_np_norm(np.kron(m1_hop, m2_hop))),
        "semicircle_vl_norm": float(_np_norm(np.kron(m1_vl, m2_vl))),
    }


def _polar_unitary(mat: ComplexArray) -> ComplexArray:
    u, _, vh = np.linalg.svd(mat)
    return np.asarray(u @ vh, dtype=np.complex128)


def momentum_berry_holonomy(r_q: float = 0.2, n_steps: int = 128) -> dict[str, Any]:
    """Compute Wilczek-Zee holonomy of positive-frequency bands around q_y = 0 circle in (q_x, q_z)."""
    I = alphabet.i()  # the chronon's i

    full_turn = alphabet.turn()
    half = full_turn / 2                                 # phases in half turns

    def _band_basis(mat: FloatArray, min_ang: float = 1e-4, max_ang: float = half - 1e-4) -> ComplexArray:
        h1 = 0.5 * (mat + mat.T)
        h2 = 0.5 * (mat - mat.T) / I
        _, vecs = np.linalg.eigh(h1 + 0.37 * h2)
        evals = _np_diag(vecs.conj().T @ mat @ vecs)
        ang = np.angle(evals)
        sel = (ang > min_ang) & (ang < max_ang)
        return np.asarray(vecs[:, sel], dtype=np.complex128)

    def _holonomy(step_fn: Any, band_tag: str) -> dict[str, Any]:
        bases: list[ComplexArray] = []
        dims: list[int] = []
        for t in range(n_steps):
            th = full_turn * float(t) / float(n_steps)
            qv = np.array([r_q * math.cos(th), 0.0, r_q * math.sin(th)], dtype=np.float64)
            step = step_fn(qv)
            if band_tag == "pos_freq":
                b = _band_basis(step)
            elif band_tag == "omega_only":
                # Isolate the single +-omega branch (cos omega = cos qx cos qy cos qz)
                h1 = 0.5 * (step + step.T)
                h2 = 0.5 * (step - step.T) / I
                _, vecs = np.linalg.eigh(h1 + 0.37 * h2)
                evals = _np_diag(vecs.conj().T @ step @ vecs)
                c_om = math.cos(r_q * math.cos(th)) * math.cos(r_q * math.sin(th))
                om = math.acos(max(-1.0, min(1.0, c_om)))
                idx = int(_np_argmin(np.abs(evals - np.exp(I * om))))
                b = np.asarray(vecs[:, idx : idx + 1], dtype=np.complex128)
            else:
                raise ValueError(band_tag)
            bases.append(b)
            dims.append(b.shape[1])

        dim_b = dims[0]
        assert all(d == dim_b for d in dims), dims
        hol = np.eye(dim_b, dtype=np.complex128)
        for t in range(n_steps):
            b0 = bases[t]
            b1 = bases[(t + 1) % n_steps]
            hol = _polar_unitary(b1.conj().T @ b0) @ hol
        evs = np.linalg.eigvals(hol)
        phases = sorted(round(float(np.angle(z) / half), 6) for z in evs)
        return {
            "band_dim": dim_b,
            "holonomy_eigenphases_over_pi": phases,
            "det_phase_over_pi": round(float(np.angle(np.linalg.det(hol)) / half), 6),
        }

    return {
        "r_q": r_q,
        "n_steps": n_steps,
        "hop8_pos_freq": _holonomy(hop8_step, "pos_freq"),
        "V_L_pos_freq": _holonomy(vl_step, "pos_freq"),
        "V_L_omega_branch": _holonomy(vl_step, "omega_only"),
    }


CONFIG_PROPOSAL_TEXT = (
    "Proposed update for law_pauli_antisymmetry in physics.config (NOT applied):\n"
    "  Keep kind='borrowed' for full multi-walker swap antisymmetry on V_L/W16 and manybody, "
    "while recording the hop-level finding in to_find:\n"
    "  'On hop8 alone (without S8), two identical C4y-eigenstates exchanged by half-turns pick up "
    "R_hop^2 tensor R_hop^2 = -1 identically (run 2278), whereas S8 couples the right factor R_x "
    "so D_8^2 tensor D_8^2 = +1 on V_L and D_16^2 tensor D_16^2 = +1 on W16; full exchange "
    "antisymmetry remains borrowed until second-factor projection (CRY-785) and dynamical "
    "two-walker transport are derived.'"
)


def run_hop_exchange_audit() -> dict[str, Any]:
    """Run all parts of Run 2278."""
    return {
        "half_turn_exchange": half_turn_exchange_audit(),
        "real_space_loops": real_space_loop_audit(),
        "momentum_berry": momentum_berry_holonomy(),
        "config_proposal": CONFIG_PROPOSAL_TEXT,
    }
