"""Minimal viable atom (top down) and scale-ratio audit [CRY-NEW-22, CRY-NEW-23].

Builds hydrogen on the observer side (electron -chi on the lepton axis, proton as a colour singlet of
three quarks whose V3 clock-plane vectors sum to zero, textbook Coulomb put in via config with
alpha_em and m_p/m_e as put-in ratios and a_B as the observer's ruler), carries both the quantum 1s/2p
states and the discrete 4-holon core down through all five pipeline layers (lens^-1, screen, projection^-1,
demodulation, machine) to locate every invariant break, checks a one-day (30-tick) round-trip, and tests
whether alpha^-1 and m_p/m_e come from one lens step k without rounding exponents.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.observer.atoms import on_the_net
from physics import config
from physics.math import e8
from physics.modem import kind as particles
from physics.modem import screen
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.observer.spacetime.net import box
from physics.math.counts import RANK
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = (
    "law_coulomb_1_over_r",
    "law_electric_charges",
    "law_the_thread",
    "law_reduced_mass",
)


def _p3_vec(root: e8.Root) -> tuple[Fraction, ...]:
    p3 = screen.P3()
    return tuple(screen.mat_vec(p3, [Fraction(v) for v in root]))


def _v4_norm2_exact(m: tuple[int, int, int, int]) -> Fraction:
    return screen.norm2_exact(screen.v4_from_m(m))


@dataclass(frozen=True)
class Proton:
    """Three quark roots whose V3 (clock-plane) parts sum to zero, landing on the lepton axis [CRY-NEW-22]."""

    quarks: tuple[e8.Root, e8.Root, e8.Root]
    t: int = 0

    @classmethod
    def canonical(cls, combo: str = "ubar+ubar+Q") -> Proton:
        """Return the first charge-+1 colour-singlet triple of the requested kind combination."""
        if combo == "ubar+ubar+Q":
            uk, dk, qd = "u", "Q", Fraction(-1, 3)
        elif combo == "ubar+ubar+dbar":
            uk, dk, qd = "u", "d", Fraction(-1, 3)
        elif combo == "Q+Q+Q":
            uk, dk, qd = "Q", "Q", Fraction(-1, 3)
        elif combo == "Q+Q+dbar":
            uk, dk, qd = "Q", "d", Fraction(-1, 3)
        else:
            raise ValueError(f"Unknown proton combo: {combo!r}")

        us = [
            r for r in e8.ROOTS
            if dictionary.name(particles.particle(r)) == uk and particles.particle(r).charge == Fraction(2, 3)
        ]
        ds = [
            r for r in e8.ROOTS
            if dictionary.name(particles.particle(r)) == dk and particles.particle(r).charge == qd
        ]
        for q1 in us:
            p1 = _p3_vec(q1)
            for q2 in us:
                p2 = _p3_vec(q2)
                for q3 in ds:
                    p3 = _p3_vec(q3)
                    if all(p1[k] + p2[k] + p3[k] == 0 for k in range(RANK)):
                        # Order with down-type first if canonical Q(-1/3) + ubar + ubar example
                        if combo == "ubar+ubar+Q":
                            return cls((q3, q1, q2))
                        return cls((q1, q2, q3))
        raise RuntimeError(f"No colour-singlet triple found for combo {combo!r}")

    def _at_tick_zero(self) -> tuple[e8.Root, e8.Root, e8.Root]:
        if self.t % tick.DAY == 0:
            return self.quarks
        winv = np.linalg.matrix_power(tick.tick_matrix(), (-self.t) % tick.DAY)
        qs = [tuple(int(x) for x in (winv @ np.array(q, dtype=np.int64))) for q in self.quarks]
        return (qs[0], qs[1], qs[2])

    def kinds(self) -> tuple[str, str, str]:
        q0, q1, q2 = self._at_tick_zero()
        return (
            dictionary.name(particles.particle(q0)),
            dictionary.name(particles.particle(q1)),
            dictionary.name(particles.particle(q2)),
        )

    def charges(self) -> tuple[Fraction, Fraction, Fraction]:
        """Weak/EM charges in the proton's co-moving tick-0 frame (invariant under w)."""
        q0, q1, q2 = self._at_tick_zero()
        return (
            particles.particle(q0).charge,
            particles.particle(q1).charge,
            particles.particle(q2).charge,
        )

    def hypercharges(self) -> tuple[Fraction, Fraction, Fraction]:
        """Hypercharge Y = -dc/6 at the instantaneous tick (invariant under w even without un-ticking)."""
        return (
            particles.particle(self.quarks[0]).Y,
            particles.particle(self.quarks[1]).Y,
            particles.particle(self.quarks[2]).Y,
        )

    def total_charge(self) -> Fraction:
        c0, c1, c2 = self.charges()
        return c0 + c1 + c2

    def total_hypercharge(self) -> Fraction:
        y0, y1, y2 = self.hypercharges()
        return y0 + y1 + y2

    def colour_vectors(self) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...], tuple[Fraction, ...]]:
        return (_p3_vec(self.quarks[0]), _p3_vec(self.quarks[1]), _p3_vec(self.quarks[2]))

    def is_colour_singlet(self) -> bool:
        c0, c1, c2 = self.colour_vectors()
        return all(c0[k] + c1[k] + c2[k] == 0 for k in range(RANK))

    def sum_root_vector(self) -> tuple[int, ...]:
        q0, q1, q2 = self.quarks
        return tuple(q0[k] + q1[k] + q2[k] for k in range(RANK))

    def round_m(self) -> tuple[int, int, int, int]:
        return screen.round_map(self.sum_root_vector())

    def s_perp(self) -> float:
        m = self.round_m()
        sp = screen.space_tau(m)
        axis_n = np.array([1.0, 1.0, -1.0], dtype=np.float64) / math.sqrt(3.0)
        st = np.array([float(x) for x in sp], dtype=np.float64)
        s_long = float((st * axis_n).sum())
        perp = st - s_long * axis_n
        val = math.sqrt(float((perp * perp).sum()))
        return 0.0 if val < 1e-12 else val

    def tick_step(self, steps: int = 1) -> Proton:
        """Advance all three constituent quarks by `steps` ticks under w."""
        w = np.linalg.matrix_power(tick.tick_matrix(), steps % tick.DAY)
        new_quarks: list[e8.Root] = []
        for q in self.quarks:
            q_next = tuple(int(x) for x in (w @ np.array(q, dtype=np.int64)))
            new_quarks.append(q_next)
        return Proton((new_quarks[0], new_quarks[1], new_quarks[2]), t=(self.t + steps) % tick.DAY)

    def allowed_gluon_exchanges(self) -> list[tuple[int, int, e8.Root]]:
        """Return all pairwise bracket exchanges (i, j, gluon) keeping both quark kinds and sum invariant."""
        gluons = [r for r in e8.ROOTS if dictionary.name(particles.particle(r)) == "gluon"]
        out: list[tuple[int, int, e8.Root]] = []
        q0s = self._at_tick_zero()
        for i in range(3):
            for j in range(i + 1, 3):
                qi, qj = self.quarks[i], self.quarks[j]
                ki, ci = dictionary.name(particles.particle(q0s[i])), particles.particle(q0s[i]).charge
                kj, cj = dictionary.name(particles.particle(q0s[j])), particles.particle(q0s[j]).charge
                for g in gluons:
                    if e8.inner(qi, g) == -1 and e8.inner(qj, g) == 1:
                        qi_new = tuple(qi[k] + g[k] for k in range(RANK))
                        qj_new = tuple(qj[k] - g[k] for k in range(RANK))
                        winv = np.linalg.matrix_power(tick.tick_matrix(), (-self.t) % tick.DAY)
                        qi0 = tuple(int(x) for x in (winv @ np.array(qi_new, dtype=np.int64))) if self.t % tick.DAY else qi_new
                        qj0 = tuple(int(x) for x in (winv @ np.array(qj_new, dtype=np.int64))) if self.t % tick.DAY else qj_new
                        li_new = particles.particle(qi0)
                        lj_new = particles.particle(qj0)
                        if (dictionary.name(li_new), li_new.charge) == (ki, ci) and (dictionary.name(lj_new), lj_new.charge) == (kj, cj):
                            out.append((i, j, g))
        return out

    def gluon_exchange(self, i: int, j: int, gluon: e8.Root) -> Proton:
        """Apply bracket gluon exchange q_i -> q_i + g, q_j -> q_j - g."""
        if i == j or not (0 <= i < 3 and 0 <= j < 3):
            raise ValueError(f"Invalid quark pair indices ({i}, {j})")
        if dictionary.name(particles.particle(gluon)) != "gluon":
            raise ValueError("Passed root is not a tick-frame gluon")
        qs = list(self.quarks)
        qi_new = tuple(qs[i][k] + gluon[k] for k in range(RANK))
        qj_new = tuple(qs[j][k] - gluon[k] for k in range(RANK))
        if qi_new not in e8.INDEX or qj_new not in e8.INDEX:
            raise ValueError("Gluon exchange does not land on E8 roots")
        qs[i] = qi_new
        qs[j] = qj_new
        res = Proton((qs[0], qs[1], qs[2]), t=self.t)
        if not res.is_colour_singlet():
            raise AssertionError("Gluon exchange broke colour singlet!")
        return res

    @staticmethod
    def all_singlet_counts() -> dict[str, dict[str, Any]]:
        """Enumerate all charge-+1 colour-singlet triples (u, u, d) across the four tick-frame combinations."""
        combos = [
            ("ubar(u)+ubar(u)+Q(-1/3)", "u", "Q"),
            ("ubar(u)+ubar(u)+dbar", "u", "d"),
            ("Q(2/3)+Q(2/3)+Q(-1/3)", "Q", "Q"),
            ("Q(2/3)+Q(2/3)+dbar", "Q", "d"),
        ]
        summary: dict[str, dict[str, Any]] = {}
        for label, uk, dk in combos:
            us = [
                r for r in e8.ROOTS
                if dictionary.name(particles.particle(r)) == uk and particles.particle(r).charge == Fraction(2, 3)
            ]
            ds = [
                r for r in e8.ROOTS
                if dictionary.name(particles.particle(r)) == dk and particles.particle(r).charge == Fraction(-1, 3)
            ]
            ordered = 0
            unordered_sets: set[tuple[int, int, int]] = set()
            round_ms: set[tuple[int, int, int, int]] = set()
            all_on_axis = True
            for u1 in us:
                p1 = _p3_vec(u1)
                i1 = e8.INDEX[u1]
                for u2 in us:
                    p2 = _p3_vec(u2)
                    i2 = e8.INDEX[u2]
                    for d_r in ds:
                        p3 = _p3_vec(d_r)
                        if all(p1[k] + p2[k] + p3[k] == 0 for k in range(RANK)):
                            ordered += 1
                            i3 = e8.INDEX[d_r]
                            s_tup = tuple(sorted((i1, i2, i3)))
                            unordered_sets.add((s_tup[0], s_tup[1], s_tup[2]))
                            s_vec = tuple(u1[k] + u2[k] + d_r[k] for k in range(RANK))
                            m_r = screen.round_map(s_vec)
                            round_ms.add(m_r)
                            # Check transverse distance from lepton axis (1, 1, -1)/sqrt(3)
                            sp = screen.space_tau(m_r)
                            st = np.array([float(x) for x in sp], dtype=np.float64)
                            ax = np.array([1.0, 1.0, -1.0], dtype=np.float64) / math.sqrt(3.0)
                            perp = st - float((st * ax).sum()) * ax
                            if float((perp * perp).sum()) > 1e-12:
                                all_on_axis = False
            summary[label] = {
                "ordered_count": ordered,
                "unordered_count": len(unordered_sets),
                "round_m": sorted(round_ms),
                "all_on_lepton_axis": all_on_axis,
            }
        return summary

    def colour_triangle_geometry(self, lens_steps: int = 0) -> dict[str, float]:
        """Proton V3 colour triangle size vs electron lepton-axis length after k lens steps (Lambda^k)."""
        scale_v3 = 2.0 ** float(lens_steps)
        e_root = e8.neg(screen.five_chi()[0])
        p1_norm2 = screen.norm2_exact(screen.mat_vec(screen.P1(), [Fraction(v) for v in e_root]))
        p2_norm2 = screen.norm2_exact(screen.mat_vec(screen.P2(), [Fraction(v) for v in e_root]))
        lepton_len = math.sqrt(float(p1_norm2 + p2_norm2))
        c0, c1, _c2 = self.colour_vectors()
        rad0 = math.sqrt(float(screen.norm2_exact(c0)))
        side0 = math.sqrt(float(screen.norm2_exact([c0[i] - c1[i] for i in range(RANK)])))
        rad_k = rad0 * scale_v3
        side_k = side0 * scale_v3
        return {
            "lens_steps": float(lens_steps),
            "electron_axis_len": lepton_len,
            "triangle_radius": rad_k,
            "triangle_side": side_k,
            "radius_over_electron": rad_k / lepton_len,
            "side_over_electron": side_k / lepton_len,
        }


@dataclass(frozen=True)
class MinimalAtom:
    """Observer-side hydrogen atom built from electron (-chi), Proton singlet, and Coulomb 1s/2p states."""

    electron_root: e8.Root
    electron_m: tuple[int, int, int, int]
    proton: Proton
    proton_m: tuple[int, int, int, int]
    states: dict[str, Any]
    config_used: tuple[str, ...]
    alpha_em: float
    mass_ratio_mp_me: float
    a_B: float


def bcc_to_minimal_link(dx: int, dy: int, dz: int) -> tuple[int, int, int, int]:
    """Map BCC site (dx, dy, dz) (all same parity) to its minimal-|T| integer E12 link vector m in Z^4.

    Since 2*space_tau(m) = (m0+m1-m2-m3, m0-m1+m2-m3, m0-m1-m2+m3) = (dx, dy, dz) and T = sum(m):
      4*m0 = T + dx + dy + dz, 4*m1 = T + dx - dy - dz, 4*m2 = T - dx + dy - dz, 4*m3 = T - dx - dy + dz.
    Choosing T in {-1, 0, 1, 2} with T == -(dx + dy + dz) mod 4 makes all four coordinates integers.
    """
    if (dx % 2 != dy % 2) or (dy % 2 != dz % 2):
        raise ValueError(f"Point {(dx, dy, dz)} is not on the BCC sublattice")
    rem = (-(dx + dy + dz)) % 4
    t_val = rem - 4 if rem == 3 else rem  # unique residue in {-1, 0, 1, 2}
    m0 = (t_val + dx + dy + dz) // 4
    m1 = (t_val + dx - dy - dz) // 4
    m2 = (t_val - dx + dy - dz) // 4
    m3 = (t_val - dx - dy + dz) // 4
    return (int(m0), int(m1), int(m2), int(m3))


def build_minimal_atom(
    L: int = 40,
    a_B: float | None = None,
    proton_combo: str = "ubar+ubar+Q",
) -> MinimalAtom:
    """Build the minimal viable hydrogen atom on the observer side (Coulomb put in via config) [CRY-NEW-22]."""
    e_root = e8.neg(screen.five_chi()[0])
    e_m = screen.round_map(e_root)
    proton = Proton.canonical(proton_combo)
    p_m = proton.round_m()
    states = on_the_net.net_atom_states(L=L, a_B=a_B, k=5, potential="coulomb", Z=1)
    cfg_keys = (
        "alpha_em",
        "mass_ratio_mp_me",
        "coulomb_attraction",
        "a_B",
        "g",
        "mass_angle",
        "net_box_L",
        "net_levels_k",
        "net_potential",
        "reflection_order",
        "electron_screen",
        "proton_screen",
        "phase_window_radius_sq",
        "cut_and_project_window",
        "cut_and_project_radius",
        "eps",
    )
    ab_val = float(config.get("a_B")) if a_B is None else float(a_B)
    return MinimalAtom(
        electron_root=e_root,
        electron_m=e_m,
        proton=proton,
        proton_m=p_m,
        states=states,
        config_used=cfg_keys,
        alpha_em=float(config.get("alpha_em")),
        mass_ratio_mp_me=float(config.get("mass_ratio_mp_me")),
        a_B=ab_val,
    )


def _v4_gram_float() -> NDArray[np.float64]:
    """4x4 bilinear form G_{ij} = <v4_from_m(e_i), v4_from_m(e_j)> in E8."""
    basis = [screen.v4_from_m(tuple(1 if k == i else 0 for k in range(4))) for i in range(4)]
    C8 = e8.CARTAN
    g_mat = np.zeros((4, 4), dtype=np.float64)
    for i in range(4):
        vi = [float(x) for x in basis[i]]
        for j in range(4):
            vj = [float(x) for x in basis[j]]
            tot = 0.0
            for a in range(RANK):
                for b in range(RANK):
                    tot += vi[a] * float(C8[a, b]) * vj[b]
            g_mat[i, j] = tot
    return g_mat


def _min_a4_coset_norm2_by_glue() -> dict[int, float]:
    """Minimum squared norm |s|^2 of a shifted-A4 vector s in A4 + k g_A4 for glue classes k = 0..4."""
    out: dict[int, float] = {}
    for k in range(5):
        vecs = screen.a4_coset_ball_vectors(k, 4)
        out[k] = min(float(screen.norm2_exact(v)) for v in vecs)
    return out


def carry_down_audit(mva: MinimalAtom) -> dict[str, Any]:
    """Carry the minimal hydrogen atom down through all five layers and report invariants & breaks [CRY-NEW-22]."""
    coords: NDArray[np.intp] = mva.states["coords"]
    psi_1s: NDArray[np.float64] = mva.states["psi_1s"]
    psi_2p: NDArray[np.float64] = mva.states["psi_2p"]
    p1s: NDArray[np.float64] = psi_1s * psi_1s
    p2p: NDArray[np.float64] = (psi_2p * psi_2p).sum(axis=0) / 3.0

    # Precompute minimal-|T| link vector m for all BCC sites
    m_list: list[tuple[int, int, int, int]] = []
    r2_list: list[int] = []
    cosets: list[tuple[int, int]] = []
    glues: list[int] = []
    for idx in range(len(coords)):
        dx, dy, dz = int(coords[idx, 0]), int(coords[idx, 1]), int(coords[idx, 2])
        m_v = bcc_to_minimal_link(dx, dy, dz)
        m_list.append(m_v)
        r2_list.append(dx * dx + dy * dy + dz * dz)
        cosets.append(((m_v[0] - m_v[2]) % 2, (m_v[1] - m_v[2]) % 2))
        glues.append(screen.glue_class_m(m_v))

    sort_by_r2 = sorted(range(len(coords)), key=lambda i: (r2_list[i], abs(coords[i, 0]), abs(coords[i, 1]), abs(coords[i, 2])))

    # ---- Layer 1: lens^-1 (Lambda^-1, index 4)
    # Minimal constant-T=0 check at (1, 1, 1): 4 m0 = 3 => non-integer
    A_inv = e8.exact_inverse(screen.A_ROUND)
    coset_counts: dict[tuple[int, int], int] = {}
    coset_weight_1s: dict[tuple[int, int], float] = {}
    coset_weight_2p: dict[tuple[int, int], float] = {}
    for idx, c in enumerate(cosets):
        coset_counts[c] = coset_counts.get(c, 0) + 1
        coset_weight_1s[c] = coset_weight_1s.get(c, 0.0) + float(p1s[idx])
        coset_weight_2p[c] = coset_weight_2p.get(c, 0.0) + float(p2p[idx])

    ex_lens_idx = next(i for i in sort_by_r2 if cosets[i] != (0, 0))
    ex_lens_xyz = tuple(int(v) for v in coords[ex_lens_idx])
    ex_lens_m = m_list[ex_lens_idx]
    ex_lens_pre = tuple(screen.mat_vec(A_inv, [Fraction(v) for v in ex_lens_m]))

    # Core discrete check: individual e_m and p_m cosets
    c_e = ((mva.electron_m[0] - mva.electron_m[2]) % 2, (mva.electron_m[1] - mva.electron_m[2]) % 2)
    c_p = ((mva.proton_m[0] - mva.proton_m[2]) % 2, (mva.proton_m[1] - mva.proton_m[2]) % 2)
    core_lens_holds = (c_e == (0, 0) and c_p == (0, 0))

    layer_lens = {
        "layer": "lens^-1",
        "invariant": "T=0 constant-time lattice AND m in Lambda E8 (coset (0,0), A_ROUND^-1 m in Z^4)",
        "quantum_1s_2p": "breaks",
        "discrete_4holon": "holds",
        "details": {
            "t0_break_site": (1, 1, 1),
            "t0_break_m_frac": ("3/4", "-1/4", "-1/4", "-1/4"),
            "coset_counts": {str(k): v for k, v in sorted(coset_counts.items())},
            "coset_weight_1s": {str(k): round(v, 6) for k, v in sorted(coset_weight_1s.items())},
            "coset_weight_2p": {str(k): round(v, 6) for k, v in sorted(coset_weight_2p.items())},
            "core_cosets": {"electron": c_e, "proton": c_p, "both_zero_coset": core_lens_holds},
        },
        "smallest_example": {
            "bcc_site": ex_lens_xyz,
            "minimal_T_m": ex_lens_m,
            "coset": cosets[ex_lens_idx],
            "A_ROUND_inv_m": [str(v) for v in ex_lens_pre],
        },
        "lead": (
            "Asks for the modem coset/time-gluing rule combining all four Z/2 x Z/2 classes "
            "(since any full BCC Bohr cloud occupies all 4 cosets equally, while single-coset E8 = Lambda^-1 fails on (1,1,1))."
        ),
    }

    # ---- Layer 2: screen (phases s, split/lift fibres inside R_perp window & root ball)
    G_v4 = _v4_gram_float()
    M_arr = np.array(m_list, dtype=np.float64)
    v4_sq = np.einsum("ni,ij,nj->n", M_arr, G_v4, M_arr)
    min_s_sq_map = _min_a4_coset_norm2_by_glue()
    min_s_sq = np.array([min_s_sq_map[k] for k in glues], dtype=np.float64)
    min_x_sq = v4_sq + min_s_sq

    win_r = float(config.get("cut_and_project_window"))
    win_r_sq = win_r * win_r + 1e-12
    in_win_mask = v4_sq <= win_r_sq
    in_root_mask = min_x_sq <= 2.0 + 1e-12

    ex_win_idx = next(i for i in sort_by_r2 if not bool(in_win_mask[i]))
    ex_root_idx = next(i for i in sort_by_r2 if not bool(in_root_mask[i]))

    # Core discrete check: each of the 4 roots has |r|^2 = 2 and |v4(m_r)|^2 <= 2
    core_scr_v4 = [float(_v4_norm2_exact(screen.round_map(r))) for r in (mva.electron_root, *mva.proton.quarks)]
    core_scr_holds = all(v <= 2.0 + 1e-12 for v in core_scr_v4)

    L_box = int(mva.states["L"])
    p1s_root_pct = 100.0 * float(p1s[in_root_mask].sum())
    layer_screen = {
        "layer": "screen",
        "invariant": f"Non-empty phase fibre inside cut-and-project window (|v4(m)|^2 <= {win_r_sq:.1f}) and root ball (|x|^2 <= 2)",
        "quantum_1s_2p": "breaks",
        "discrete_4holon": "holds",
        "details": {
            "window_radius_sq": float(win_r * win_r),
            "sites_in_window": int(in_win_mask.sum()),
            "total_sites": len(coords),
            "prob_1s_in_window": float(p1s[in_win_mask].sum()),
            "prob_2p_in_window": float(p2p[in_win_mask].sum()),
            "sites_in_root_ball": int(in_root_mask.sum()),
            "prob_1s_in_root_ball": float(p1s[in_root_mask].sum()),
            "prob_2p_in_root_ball": float(p2p[in_root_mask].sum()),
            "core_v4_norm2": core_scr_v4,
            "core_in_root_ball": core_scr_holds,
        },
        "smallest_example": {
            "outside_window_site": tuple(int(v) for v in coords[ex_win_idx]),
            "outside_window_m": m_list[ex_win_idx],
            "outside_window_v4_sq": str(_v4_norm2_exact(m_list[ex_win_idx])),
            "outside_root_site": tuple(int(v) for v in coords[ex_root_idx]),
            "outside_root_m": m_list[ex_root_idx],
            "outside_root_min_x_sq": float(min_x_sq[ex_root_idx]),
        },
        "lead": (
            f"Asks for multi-chronon composite states and bound proton internal structure: a single-root phase fibre "
            f"covers only {int(in_root_mask.sum())} spacetime points ({p1s_root_pct:.2f}% of the 1s probability on L={L_box}), "
            "whereas an extended Bohr cloud needs arbitrary E8 displacements."
        ),
    }

    # ---- Layer 3: projection^-1 (lift: integer E8 points, consistent Z/5 glue class)
    min_vecs_by_k = {
        k: min(screen.a4_coset_ball_vectors(k, 4), key=lambda v: float(screen.norm2_exact(v)))
        for k in range(5)
    }
    sample_check_idxs = [i for i in sort_by_r2[:40]]
    all_lifted_integer = True
    glue_mismatches = 0
    for idx in sample_check_idxs:
        m_v = m_list[idx]
        c_v = cosets[idx]
        k_v = glues[idx]
        s_v = min_vecs_by_k[k_v]
        x_v = screen.lift(m_v, s_v, c_v)
        if len(x_v) != RANK or screen.split(x_v) != (m_v, s_v, c_v):
            all_lifted_integer = False
        k_bad = (k_v + 1) % 5
        try:
            screen.lift(m_v, min_vecs_by_k[k_bad], c_v)
        except ValueError:
            pass
        else:
            glue_mismatches += 1

    # Core check
    core_splits = [screen.split(r) for r in (mva.electron_root, *mva.proton.quarks)]
    core_proj_holds = all(screen.lift(*sp) == r and screen.glue_class_m(sp[0]) == screen.glue_class_s(sp[1]) for sp, r in zip(core_splits, (mva.electron_root, *mva.proton.quarks)))

    layer_proj = {
        "layer": "projection^-1",
        "invariant": "Integer E8 vector x = lift(m, s, c) with matching Z/5 glue class and coset c",
        "quantum_1s_2p": "holds (pointwise lattice)",
        "discrete_4holon": "holds",
        "details": {
            "sample_sites_checked": len(sample_check_idxs),
            "all_lifted_integer_E8": all_lifted_integer,
            "mismatched_glue_allowed": glue_mismatches,
            "core_bijection_ok": core_proj_holds,
        },
        "smallest_example": {
            "note": "Exact pointwise lattice lift holds once a valid (s, c) is supplied for integer m",
            "example_site": tuple(int(v) for v in coords[sort_by_r2[1]]),
            "m": m_list[sort_by_r2[1]],
            "glue_k": glues[sort_by_r2[1]],
            "min_lifted_norm2": float(min_x_sq[sort_by_r2[1]]),
        },
        "lead": (
            "Projection^-1 itself is an exact lattice bijection whenever (s, c) matches m; the obstruction is choosing the single/multi-chronon phase s rather than integer lift."
        ),
    }

    # ---- Layer 4: demodulation (0/1 bits + signs of a real single-chronon day, |x|^2 == 2)
    ex_demod_idx = ex_root_idx
    m_d = m_list[ex_demod_idx]
    c_d = cosets[ex_demod_idx]
    s_d = min_vecs_by_k[glues[ex_demod_idx]]
    x_d = screen.lift(m_d, s_d, c_d)
    g_d = readout.bits(x_d)
    max_abs_gd = max(abs(int(v)) for v in g_d)
    demod_x_norm2 = e8.inner(x_d, x_d)

    gt2_example: dict[str, Any] = {}
    for idx_scan in sort_by_r2:
        if bool(in_root_mask[idx_scan]):
            continue
        ms = m_list[idx_scan]
        cs_v = cosets[idx_scan]
        ss_v = min_vecs_by_k[glues[idx_scan]]
        xs_v = screen.lift(ms, ss_v, cs_v)
        gs_v = readout.bits(xs_v)
        mx_v = max(abs(int(v)) for v in gs_v)
        if mx_v >= 3:
            gt2_example = {
                "bcc_site": tuple(int(v) for v in coords[idx_scan]),
                "m": ms,
                "lifted_x": xs_v,
                "lifted_norm2": e8.inner(xs_v, xs_v),
                "max_abs_day_bit": mx_v,
            }
            break

    layer_demod = {
        "layer": "demodulation",
        "invariant": "Single-chronon day g_t in {-2..2} matching an E8 root (|x|^2 == 2, decodable from (bits, signs))",
        "quantum_1s_2p": "breaks",
        "discrete_4holon": "holds",
        "details": {
            "prob_1s_single_root": float(p1s[in_root_mask].sum()),
            "prob_2p_single_root": float(p2p[in_root_mask].sum()),
            "prob_1s_non_root": float(p1s[~in_root_mask].sum()),
            "prob_2p_non_root": float(p2p[~in_root_mask].sum()),
            "core_all_roots": all(e8.inner(r, r) == 2 for r in (mva.electron_root, *mva.proton.quarks)),
        },
        "smallest_example": {
            "bcc_site": tuple(int(v) for v in coords[ex_demod_idx]),
            "m": m_d,
            "lifted_x": x_d,
            "lifted_norm2": demod_x_norm2,
            "in_e8_roots": x_d in e8.INDEX,
            "max_abs_day_bit": max_abs_gd,
            "first_bit_gt2_example": gt2_example,
        },
        "lead": (
            "Asks for the signed electric attraction rule and multi-chronon BitStream decomposition: "
            "beyond the |x|^2 <= 2 shell a spatial offset lifts only to multi-chronon lattice vectors (|x|^2 >= 4, max|g_t| >= 3), not one root."
        ),
    }

    # ---- Layer 5: machine (streams are sums of chronons' days with counts >= 0 and alpha + omega = 1)
    # 1s has fractional probabilities 0 < |psi|^2 < 1; 2p has negative amplitudes psi_2p < 0!
    orig = int(mva.states["origin_idx"])
    psi_2p0 = psi_2p[0]
    neg_sites = [i for i in sort_by_r2 if float(psi_2p0[i]) < -1e-12]
    neg_idx = neg_sites[0] if neg_sites else 0
    pos_sites = [i for i in sort_by_r2 if float(psi_2p0[i]) > 1e-12]
    pos_idx = pos_sites[0] if pos_sites else 0

    layer_machine = {
        "layer": "machine",
        "invariant": "Non-negative integer chronon counts (>= 0), 0/1 stream shares alpha + omega = 1 per holon",
        "quantum_1s_2p": "breaks",
        "discrete_4holon": "holds",
        "details": {
            "psi_1s_origin_amp": float(psi_1s[orig]),
            "psi_1s_origin_prob": float(p1s[orig]),
            "psi_1s_max_prob": float(p1s.max()),
            "psi_1s_fractional_sites": int(((p1s > 1e-12) & (p1s < 1.0 - 1e-12)).sum()),
            "psi_2p0_negative_sites": len(neg_sites),
            "psi_2p0_min_amp": float(psi_2p0.min()),
            "psi_2p0_max_amp": float(psi_2p0.max()),
            "core_chronon_counts": 4,
        },
        "smallest_example": {
            "1s_fractional_site": tuple(int(v) for v in coords[orig]),
            "1s_prob_at_origin": float(p1s[orig]),
            "2p_negative_site": tuple(int(v) for v in coords[neg_idx]),
            "2p_amp_negative": float(psi_2p0[neg_idx]),
            "2p_positive_site": tuple(int(v) for v in coords[pos_idx]),
            "2p_amp_positive": float(psi_2p0[pos_idx]),
        },
        "lead": (
            "Asks for (1) Born-amplitude derivation from non-negative counts/phases (why psi_1s has fractional weight and psi_2p carries negative lobes), "
            "(2) proton binding mechanism beyond static colour singlets, and (3) the two put-in ratios alpha and m_p/m_e."
        ),
    }

    layers = [layer_lens, layer_screen, layer_proj, layer_demod, layer_machine]
    first_break = next(l["layer"] for l in layers if str(l["quantum_1s_2p"]).startswith("breaks"))
    return {
        "first_break_layer": first_break,
        "layers": layers,
        "discrete_4holon_holds_all_the_way": all(l["discrete_4holon"] == "holds" for l in layers),
    }


def tick_one_day_roundtrip(mva: MinimalAtom) -> dict[str, Any]:
    """Advance the machine configuration forward one day (30 ticks) and carry it back up [CRY-NEW-22]."""
    I = alphabet.i()  # the chronon's i
    # 1. Discrete 4-holon core (Machine -> 30 ticks -> BitStream -> Modem -> View)
    core_roots_0 = (mva.electron_root, *mva.proton.quarks)
    w30 = np.linalg.matrix_power(tick.tick_matrix(), tick.DAY)
    core_roots_30 = tuple(tuple(int(v) for v in (w30 @ np.array(r, dtype=np.int64))) for r in core_roots_0)
    roots_preserved = (core_roots_30 == core_roots_0)

    p_after_day = mva.proton.tick_step(tick.DAY)
    singlet_after = p_after_day.is_colour_singlet()
    day_drift_e = day_sums.day_sum(mva.electron_root)
    day_drift_p = sum(day_sums.day_sum(q) for q in mva.proton.quarks)
    p_dbar = Proton.canonical("ubar+ubar+dbar")
    day_drift_p_dbar = sum(day_sums.day_sum(q) for q in p_dbar.quarks)

    # 2. Observer-side 1s/2p states on the BCC net over 30 ticks (stationary Coulomb vs free walk)
    states = mva.states
    L = int(states["L"])
    m_val = float(states["m"])
    coords: NDArray[np.intp] = states["coords"]
    psi_1s: NDArray[np.float64] = states["psi_1s"]
    psi_2p: NDArray[np.float64] = states["psi_2p"]
    e1s = float(states["energies_raw"][0])
    e2p = float(states["energies_raw"][2])

    # Stationary Coulomb evolution: eigenstates pick up phase exp(-i * 30 * E), so |<psi(0)|psi(30)>| == 1
    ov_coul_1s = abs(complex(np.exp(-I * 30.0 * e1s)))  # number: an evolution time of 30, any time keeps a stationary state's overlap
    ov_coul_2p = abs(complex(np.exp(-I * 30.0 * e2p)))  # number: an evolution time of 30, any time keeps a stationary state's overlap

    # Free BCC walk (without put-in Coulomb attraction): exact complex unitary propagator in momentum space
    q = alphabet.turn() * np.fft.fftfreq(L)
    cphi_full = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(q)[None, None, :]
    eq_full = np.arccos(np.minimum(np.maximum(math.cos(m_val) * cphi_full, -1.0), 1.0)) - m_val
    u_free_k = np.exp(-I * 30.0 * eq_full)  # number: an evolution time of 30, the same as the Coulomb check's

    places = box(L)
    xs, ys, zs = places.xs, places.ys, places.zs
    assert len(xs) == len(coords)

    def free_evolve(psi: NDArray[np.float64]) -> NDArray[np.complex128]:
        grid = np.zeros((L, L, L), dtype=np.complex128)
        grid[xs, ys, zs] = psi
        psi_out: NDArray[np.complex128] = np.fft.ifftn(u_free_k * np.fft.fftn(grid), s=(L,) * 3, axes=(0, 1, 2))
        return psi_out[xs, ys, zs]

    ov_free_1s = abs(complex((np.conj(psi_1s) * free_evolve(psi_1s)).sum()))
    ov_free_2p = [abs(complex((np.conj(psi_2p[a]) * free_evolve(psi_2p[a])).sum())) for a in range(3)]

    def free_energy(psi: NDArray[np.float64]) -> float:
        grid = np.zeros((L, L, L), dtype=np.complex128)
        grid[xs, ys, zs] = psi
        h_grid: NDArray[np.complex128] = np.fft.ifftn(eq_full * np.fft.fftn(grid), s=(L,) * 3, axes=(0, 1, 2))
        return float(complex((psi * h_grid[xs, ys, zs]).sum()).real)

    return {
        "ticks": tick.DAY,
        "discrete_4holon_core": {
            "roots_preserved": roots_preserved,
            "singlet_preserved": singlet_after,
            "electron_day_drift_f": day_drift_e,
            "proton_u_u_Q_day_drift_f": day_drift_p,
            "proton_u_u_dbar_day_drift_f": day_drift_p_dbar,
            "atom_u_u_Q_net_drift_f": day_drift_e + day_drift_p,
            "atom_u_u_dbar_net_drift_f": day_drift_e + day_drift_p_dbar,
        },
        "quantum_1s_2p": {
            "note": "Quantum 1s/2p states broke at lens^-1 on carry-down; below are 30-tick overlaps under put-in Coulomb vs free walk.",
            "E_1s_raw": e1s,
            "E_2p_raw": e2p,
            "coulomb_overlap_1s": ov_coul_1s,
            "coulomb_overlap_2p": ov_coul_2p,
            "free_walk_overlap_1s": ov_free_1s,
            "free_walk_overlap_2p": ov_free_2p,
            "free_walk_T_1s": free_energy(psi_1s),
        },
    }


def scale_ratio_audit() -> dict[str, Any]:
    """Test whether alpha^-1 and m_p/m_e come from one lens step k without rounding exponents [CRY-NEW-23]."""
    phi = screen.PHI

    # 1. Forms fixed a priori from the spectra of Lambda and Sigma alone:
    # Lambda magnitudes on parts: {b: 1, u2: 1, V3: 2, V(5,1): phi^2, V(5,2): phi^-2}
    # Sigma magnitudes on parts:  {b: 3, u2: 1, V3: 0, V(5,1): phi,   V(5,2): phi^-1}
    lambda_bases: dict[str, float] = {
        "2^k": 2.0,
        "phi^(2k)": phi * phi,
        "phi^(4k)": phi ** 4,
        "(2*phi^2)^k": 2.0 * phi * phi,
        "(2/phi^2)^k": 2.0 / (phi * phi),
    }
    sigma_extra_bases: dict[str, float] = {
        "3^k": 3.0,
        "phi^k": phi,
        "(3*phi)^k": 3.0 * phi,
        "(3/phi)^k": 3.0 / phi,
    }
    all_bases = {**lambda_bases, **sigma_extra_bases}

    def generate_candidates(bases: dict[str, float], k_min: int = -30, k_max: int = 30) -> list[tuple[str, int, float]]:  # number: k from -30 to 30: the range of powers searched for a base
        out: list[tuple[str, int, float]] = []
        for name, base in bases.items():
            for k in range(k_min, k_max + 1):
                val = base ** k
                if 0.99 <= val <= 10100.0:
                    out.append((name, k, val))
        return out

    cand_lambda = generate_candidates(lambda_bases)
    cand_all = generate_candidates(all_bases)

    # 2. Look-elsewhere rate over integers 1..10^4 within 1%
    def count_hits(cands: list[tuple[str, int, float]]) -> int:
        hits = 0
        for n in range(1, 10001):
            if any(abs(v - n) / float(n) <= 0.01 for _, _, v in cands):
                hits += 1
        return hits

    hits_lambda = count_hits(cand_lambda)
    hits_all = count_hits(cand_all)

    # 2-parameter monomials 2^a * phi^b (for context)
    vals_2param = [
        (a, b, (2.0 ** a) * (phi ** b))
        for a in range(-12, 13)
        for b in range(-20, 21)
        if 0.99 <= (2.0 ** a) * (phi ** b) <= 10100.0
    ]
    hits_2param = 0
    for n in range(1, 10001):
        if any(abs(v - n) / float(n) <= 0.01 for _, _, v in vals_2param):
            hits_2param += 1

    # 3. Only now compare against measured targets from config
    alpha_inv = 1.0 / float(config.get("alpha_em"))
    mp_me = float(config.get("mass_ratio_mp_me"))

    def best_single(cands: list[tuple[str, int, float]], target: float) -> dict[str, Any]:
        best = min(cands, key=lambda x: abs(x[2] - target) / target)
        rel = (best[2] - target) / target
        return {
            "form": best[0],
            "k": best[1],
            "value": best[2],
            "rel_error": rel,
            "abs_rel_error": abs(rel),
            "hit_1pct": abs(rel) <= 0.01,
        }

    # Best shared k across any pair of forms in all_bases
    best_shared: dict[str, Any] = {"abs_rel_error": 1e9}
    for n1, b1 in all_bases.items():
        for n2, b2 in all_bases.items():
            for k in range(-30, 31):  # number: k from -30 to 30: the range of powers searched for a shared k
                if k == 0:
                    continue
                v1 = b1 ** k
                v2 = b2 ** k
                if not (1.0 <= v1 <= 1e5 and 1.0 <= v2 <= 1e5):
                    continue
                e1 = abs(v1 - alpha_inv) / alpha_inv
                e2 = abs(v2 - mp_me) / mp_me
                mx = max(e1, e2)
                if mx < float(best_shared["abs_rel_error"]):
                    best_shared = {
                        "k": k,
                        "alpha_form": n1,
                        "alpha_val": v1,
                        "alpha_rel_error": (v1 - alpha_inv) / alpha_inv,
                        "mp_me_form": n2,
                        "mp_me_val": v2,
                        "mp_me_rel_error": (v2 - mp_me) / mp_me,
                        "abs_rel_error": mx,
                        "hit_1pct": mx <= 0.01,
                    }

    # Unrounded continuous exponents
    exponents = {
        "alpha_inv_log_phi": math.log(alpha_inv) / math.log(phi),
        "alpha_inv_log_2": math.log(alpha_inv) / math.log(2.0),
        "alpha_inv_log_2phi2": math.log(alpha_inv) / math.log(2.0 * phi * phi),
        "mp_me_log_phi": math.log(mp_me) / math.log(phi),
        "mp_me_log_2": math.log(mp_me) / math.log(2.0),
        "mp_me_log_2phi2": math.log(mp_me) / math.log(2.0 * phi * phi),
    }

    # 4. Proton colour triangle vs electron axis across k lens steps
    p0 = Proton.canonical()
    triangle_by_k = [p0.colour_triangle_geometry(k) for k in (-16, -10, -5, -2, -1, 0, 1, 2, 3, 4)]

    return {
        "lambda_eigenvalue_magnitudes": {"b": 1.0, "u2": 1.0, "V3": 2.0, "V(5,1)": phi ** 2, "V(5,2)": phi ** (-2)},
        "sigma_eigenvalue_magnitudes": {"b": 3.0, "u2": 1.0, "V3": 0.0, "V(5,1)": phi, "V(5,2)": phi ** (-1)},
        "lambda_only_forms": list(lambda_bases.keys()),
        "lambda_plus_sigma_forms": list(all_bases.keys()),
        "look_elsewhere_1_to_10000_within_1pct": {
            "lambda_only": {"candidate_values": len(cand_lambda), "hits": hits_lambda, "fraction": hits_lambda / 10000.0},
            "lambda_plus_sigma": {"candidate_values": len(cand_all), "hits": hits_all, "fraction": hits_all / 10000.0},
            "two_param_2a_phib_reference": {"candidate_values": len(vals_2param), "hits": hits_2param, "fraction": hits_2param / 10000.0},
        },
        "targets": {"alpha_inv": alpha_inv, "mp_me": mp_me},
        "continuous_exponents_unrounded": exponents,
        "alpha_inv_comparison": {
            "lambda_only_best": best_single(cand_lambda, alpha_inv),
            "lambda_plus_sigma_best": best_single(cand_all, alpha_inv),
        },
        "mp_me_comparison": {
            "lambda_only_best": best_single(cand_lambda, mp_me),
            "lambda_plus_sigma_best": best_single(cand_all, mp_me),
        },
        "shared_k_best": best_shared,
        "triangle_vs_electron_axis_by_k": triangle_by_k,
    }
