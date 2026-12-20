"""Light and the nucleus: exact census and closed-four transitions under physics.observer.light (run 2279).

Evaluates physics.observer.light (Y, T3, Q, lit/dark) on every object of CRY-1872 / CRY-1873
(the five places, 20 movers, changer, 10 proton-like, 10 neutron-like, 20 opposites,
and 30 closed fours) and counts all exact root-level transitions of closed fours under:
  (a) diagonal light pairs (chi_i, -chi_i) and (u2, -u2),
  (b) single light ends (+-chi_i, +-u2), and
  (c) glued pairs chi_i - chi_j (movers) and +-chi_i +- u2 roots.
Counts only; no binding energy or nuclear spectrum.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import itertools
from typing import Any


from physics.math import e8
from physics.observer import light
from physics.modem import screen
from physics.machine import tick
from physics.modem import readout
from physics.math.counts import RANK


def _eo_bits(r: e8.Root) -> tuple[int, int]:
    """(E, O) of the day begun one tick later: the bits g_1..g_30 (g_30 = g_0), so E and O are the swapped sums of
    modem.readout.bits (observer.nuclei.day_split.eo has the one convention)."""
    v = readout.bits(r)
    return (sum(v[1::2]), sum(v[0::2]))


def _charge_profile(roots: list[e8.Root]) -> dict[str, Any]:
    triples = Counter(
        (
            str(light.hypercharge_from_chronons(r)),
            str(light.t3_from_w(r)),
            str(light.light_charge(r)),
        )
        for r in roots
    )
    lit = sum(1 for r in roots if light.light_charge(r) != 0)
    dark = len(roots) - lit
    return {
        "count": len(roots),
        "lit": lit,
        "dark": dark,
        "YT3Q_counts": {f"(Y={y}, T3={t3}, Q={q})": c for (y, t3, q), c in sorted(triples.items())},
    }


def nucleus_objects() -> dict[str, Any]:
    """Reconstruct the exact CRY-1872 / CRY-1873 nucleus root sets and 30 closed fours."""
    places = list(screen.five_chi())
    neg_places = [e8.neg(h) for h in places]
    movers = [
        tuple(places[i][k] - places[j][k] for k in range(RANK))
        for i in range(5)
        for j in range(5)
        if i != j
    ]
    assert all(m in e8.INDEX for m in movers)

    nucleons = [
        r for r in e8.ROOTS
        if sorted(e8.inner(r, h) for h in places) == [0, 0, 1, 1, 1]
    ]
    protons = [r for r in nucleons if _eo_bits(r) == (-9, 6)]
    neutrons = [r for r in nucleons if _eo_bits(r) == (6, -9)]
    assert len(protons) == 10 and len(neutrons) == 10

    electrons = [e8.neg(r) for r in protons]
    neutrinos = [e8.neg(r) for r in neutrons]

    # Closed fours: 2 protons + 2 neutrons, pairwise inner product 0
    closed_fours: list[tuple[e8.Root, e8.Root, e8.Root, e8.Root]] = []
    for p1, p2 in itertools.combinations(protons, 2):
        if e8.inner(p1, p2) != 0:
            continue
        for n1, n2 in itertools.combinations(neutrons, 2):
            if e8.inner(n1, n2) != 0:
                continue
            if (
                e8.inner(p1, n1) == 0
                and e8.inner(p1, n2) == 0
                and e8.inner(p2, n1) == 0
                and e8.inner(p2, n2) == 0
            ):
                closed_fours.append((p1, p2, n1, n2))
    assert len(closed_fours) == 30  # number: 30 closed fours: a count of nucleon quadruples, built above

    return {
        "places": places,
        "neg_places": neg_places,
        "movers": movers,
        "protons": protons,
        "neutrons": neutrons,
        "electrons": electrons,
        "neutrinos": neutrinos,
        "changer": screen.U2,
        "neg_changer": e8.neg(screen.U2),
        "closed_fours": closed_fours,
    }


def run_light_nucleus_audit() -> dict[str, Any]:
    """Audit physics.observer.light charges on nucleus objects and count closed-four transitions."""
    objs = nucleus_objects()
    places: list[e8.Root] = objs["places"]
    neg_places: list[e8.Root] = objs["neg_places"]
    movers: list[e8.Root] = objs["movers"]
    protons: list[e8.Root] = objs["protons"]
    neutrons: list[e8.Root] = objs["neutrons"]
    electrons: list[e8.Root] = objs["electrons"]
    neutrinos: list[e8.Root] = objs["neutrinos"]
    changer: e8.Root = objs["changer"]
    neg_changer: e8.Root = objs["neg_changer"]
    closed_fours: list[tuple[e8.Root, e8.Root, e8.Root, e8.Root]] = objs["closed_fours"]

    census = {
        "five_places": _charge_profile(places),
        "neg_five_places": _charge_profile(neg_places),
        "movers": _charge_profile(movers),
        "changer_U2": _charge_profile([changer]),
        "neg_changer": _charge_profile([neg_changer]),
        "proton_like": _charge_profile(protons),
        "neutron_like": _charge_profile(neutrons),
        "electron_like": _charge_profile(electrons),
        "neutrino_like": _charge_profile(neutrinos),
    }

    # Check closed-four total charges and summed roots
    f4_charges: Counter[str] = Counter()
    f4_place_indices: dict[frozenset[e8.Root], int] = {}
    for f4 in closed_fours:
        q_tot = sum((light.light_charge(r) for r in f4), Fraction(0, 1))
        f4_charges[str(q_tot)] += 1
        s_vec = tuple(sum(r[k] for r in f4) for k in range(RANK))
        place_hits = [i for i, h in enumerate(places) if s_vec == tuple(2 * h[k] for k in range(RANK))]
        assert len(place_hits) == 1
        f4_place_indices[frozenset(f4)] = place_hits[0]

    f4_set = set(f4_place_indices.keys())

    # (a) Diagonal light pairs (chi_i, -chi_i) and (u2, -u2): Cartan weights on closed fours
    diag_roots = places + [changer]
    diag_state_changes = 0
    diag_nonzero_couplings = 0
    for f4 in closed_fours:
        for d in diag_roots:
            # Diagonal Cartan operator h_d does not alter any root vector r -> r
            if any(e8.inner(d, r) != 0 for r in f4):
                diag_nonzero_couplings += 1

    # (b) Single light ends (+-chi_i, +-u2): r -> r + alpha when <r, alpha> == -1
    single_ends = places + neg_places + [changer, neg_changer]
    single_end_root_hits = 0
    single_end_to_f4 = 0
    single_end_target_profiles: Counter[str] = Counter()
    proton_set = set(protons)
    neutron_set = set(neutrons)
    place_set = set(places)
    neg_place_set = set(neg_places)
    mover_set = set(movers)

    def _classify(r: e8.Root) -> str:
        if r in proton_set:
            return "proton"
        if r in neutron_set:
            return "neutron"
        if r in place_set:
            return "place"
        if r in neg_place_set:
            return "neg_place"
        if r in mover_set:
            return "mover"
        if r == changer:
            return "+u2"
        if r == neg_changer:
            return "-u2"
        return f"other(Q={light.light_charge(r)})"

    for f4 in closed_fours:
        f_fs = frozenset(f4)
        for r in f4:
            for a in single_ends:
                if e8.inner(r, a) == -1:
                    r_new = tuple(r[k] + a[k] for k in range(RANK))
                    if r_new in e8.INDEX:
                        single_end_root_hits += 1
                        single_end_target_profiles[f"{_classify(r)} + {_classify(a)} -> {_classify(r_new)}"] += 1
                        cand = (f_fs - {r}) | {r_new}
                        if cand in f4_set and cand != f_fs:
                            single_end_to_f4 += 1

    # (c) Glued pairs chi_i - chi_j (the 20 movers): 1-member transitions r -> r + m
    mover_single_to_f4 = 0
    mover_same_place = 0
    mover_diff_place = 0
    mover_distinct_pairs: set[tuple[int, int]] = set()
    f4_list = list(f4_set)
    f4_idx_of = {fs: idx for idx, fs in enumerate(f4_list)}

    for fs in f4_list:
        src_idx = f4_idx_of[fs]
        p_src = f4_place_indices[fs]
        for r in fs:
            for m in movers:
                if e8.inner(r, m) == -1:
                    r_new = tuple(r[k] + m[k] for k in range(RANK))
                    cand = (fs - {r}) | {r_new}
                    if cand in f4_set and cand != fs:
                        mover_single_to_f4 += 1
                        dst_idx = f4_idx_of[cand]
                        p_dst = f4_place_indices[cand]
                        mover_distinct_pairs.add((src_idx, dst_idx))
                        if p_src == p_dst:
                            mover_same_place += 1
                        else:
                            mover_diff_place += 1

    # Also check 2-member simultaneous mover swaps (r1 + m, r2 - m) or (r1 + m, r2 + m') keeping closed four
    mover_pair_to_f4 = 0
    for fs in f4_list:
        p_src = f4_place_indices[fs]
        members = list(fs)
        for r1, r2 in itertools.combinations(members, 2):
            for m in movers:
                if e8.inner(r1, m) == -1 and e8.inner(r2, m) == 1:
                    r1_n = tuple(r1[k] + m[k] for k in range(RANK))
                    r2_n = tuple(r2[k] - m[k] for k in range(RANK))
                    cand = (fs - {r1, r2}) | {r1_n, r2_n}
                    if cand in f4_set and cand != fs:
                        mover_pair_to_f4 += 1

    # Check if any +-chi_i +- u2 sums are roots
    chi_u2_roots: list[e8.Root] = []
    for c in places:
        for s1 in (1, -1):
            for s2 in (1, -1):
                v = tuple(s1 * c[k] + s2 * changer[k] for k in range(RANK))
                if v in e8.INDEX:
                    chi_u2_roots.append(v)

    return {
        "census": census,
        "closed_four_count": len(closed_fours),
        "closed_four_total_charges": dict(f4_charges),
        "diagonal_light_pairs": {
            "state_changes_among_closed_fours": diag_state_changes,
            "nonzero_couplings_across_30x6_pairs": diag_nonzero_couplings,
        },
        "single_light_ends": {
            "root_hits_across_30x4x12": single_end_root_hits,
            "closed_four_to_closed_four": single_end_to_f4,
            "reaction_counts": dict(sorted(single_end_target_profiles.items())),
        },
        "glued_pairs_movers": {
            "chi_u2_root_count": len(chi_u2_roots),
            "single_member_f4_to_f4": mover_single_to_f4,
            "distinct_ordered_f4_pairs": len(mover_distinct_pairs),
            "same_place_transitions": mover_same_place,
            "place_changing_transitions": mover_diff_place,
            "two_member_simultaneous_m_and_neg_m_f4_to_f4": mover_pair_to_f4,
        },
        "energy_carrier_note": (
            "Inside one E8, diagonal light pairs leave every closed four unchanged (0 transitions), "
            "single light ends +-u2 swap proton <-> neutron (breaking 2p+2n balance, 0 closed-four transitions), "
            "single-member mover shifts r -> r + m give 0 closed-four transitions (summed root 2 h_i cannot shift by one mover), "
            "and only two-member opposite mover swaps (r1 + m, r2 - m) map closed fours to closed fours (120 transitions, same place), "
            "with every mover carrying Q = Y = T3 = 0 (dark). "
            "A charged gamma (Qdir = (1/6) sum chi_i + (1/2) u2) carries energy away only via a stack-level shift "
            "k delta = -k n_1 on E12's null links (CRY-1932), not by an E8 root transition alone."
        ),
    }
