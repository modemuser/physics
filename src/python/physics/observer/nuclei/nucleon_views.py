"""Nucleon in the projection, lens, relativistic, quantum, statistical and Newtonian views (run 2473)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

from physics.observer import light
from physics import observer
from physics.modem import kind as P
from physics.observer.light import exchange
from physics.modem.screen import reflect as F
from physics.modem.projection import lens
from physics.modem import modulation as M, projection as J
from physics.observer.nuclei import few_body, seesaws as S, spin_isospin
from physics.observer.particles import hadrons
from physics.data import pdg as PM
from physics.observer.matter.thermo import information

BORROWED_LAWS: tuple[str, ...] = ()


def nucleon_projection() -> dict[str, Any]:
    """Exact projection (E_e, E_o, B, p, u, N, psi^2, m^2) for all 10 proton and 10 neutron slot roots."""
    sl = S.all_slots()
    p_info = {"count": len(sl), "sides": set(), "u": set(), "N": set(), "psi2": set(), "m2": set()}
    n_info = {"count": len(sl), "sides": set(), "u": set(), "N": set(), "psi2": set(), "m2": set()}
    triples_ok = True
    p_triples = S.quark_triples(sl[0], "p")
    n_triples = S.quark_triples(sl[0], "n")
    for tr in p_triples:
        if tr[0] + tr[1] + tr[2] != S.proton(sl[0]):
            triples_ok = False
    for tr in n_triples:
        if tr[0] + tr[1] + tr[2] != S.neutron(sl[0]):
            triples_ok = False

    for k in sl:
        for fn, info in ((S.proton, p_info), (S.neutron, n_info)):
            r = fn(k)
            ev, od = F.sides(r)
            h = J.from_counts(od, ev)
            info["sides"].add((ev, od))
            info["u"].add(h.u)
            info["N"].add(h.N)
            info["psi2"].add(h.psi2)
            info["m2"].add(4 * ev * od)

    return {
        "proton": p_info,
        "neutron": n_info,
        "proton_triples_count": len(p_triples),
        "neutron_triples_count": len(n_triples),
        "triples_sum_to_root": triples_ok,
    }


def nucleon_lens() -> dict[str, Any]:
    """Depth y = +-artanh(1/5), sech^2 y = 24/25, focus weights, and colour brightness b_3 on nucleon vs quarks."""
    sl = S.all_slots()
    p_r = S.proton(sl[0])
    n_r = S.neutron(sl[0])
    ep, op = F.sides(p_r)
    en, on = F.sides(n_r)
    yp = observer.from_counts(op, ep).y
    yn = observer.from_counts(on, en).y
    sech2 = 1.0 / (math.cosh(yp) ** 2)
    weights_equal = all(
        abs(lens.focus_weight(d, yp) - lens.focus_weight(d, yn)) < 1e-14
        for d in M.DIVISORS_30
    )
    nuc_b3 = {M.brightness(S.proton(k))[3] for k in sl} | {M.brightness(S.neutron(k))[3] for k in sl}
    q_b3 = {M.brightness(q)[3] for tr in S.quark_triples(sl[0], "p") for q in tr}
    return {
        "y_proton": yp,
        "y_neutron": yn,
        "sech2_y": sech2,
        "focus_weights_equal": weights_equal,
        "nucleon_b3": nuc_b3,
        "quark_b3": q_b3,
    }


def nucleon_relativistic_vs_pdg() -> dict[str, Any]:
    """Compare holon bare nucleon mass (6 sqrt 6) against PDG (data.pdg) and quark EM self-energy."""
    sl = S.all_slots()
    p0, n0, e0 = S.proton(sl[0]), S.neutron(sl[0]), S.electron(sl[0])
    m2_p = 4 * F.sides(p0)[0] * F.sides(p0)[1]
    m2_n = 4 * F.sides(n0)[0] * F.sides(n0)[1]
    e_p = sum(F.sides(p0))
    e_e = sum(F.sides(e0))

    mp = PM.mass("S016").value
    mn = PM.mass("S017").value
    me = PM.mass("S003").value
    mu_q = PM.mass("Q002").value
    md_q = PM.mass("Q001").value
    em_diff = hadrons.own_light_by_roots(*hadrons.UP_UP_DOWN) - hadrons.own_light_by_roots(*hadrons.UP_DOWN_DOWN)
    return {
        "holon_m2": m2_p,
        "holon_mn_minus_mp": math.sqrt(m2_n) - math.sqrt(m2_p),
        "holon_mp_over_meL": Fraction(e_p, e_e),
        "pdg_mp_mev": mp,
        "pdg_mn_mev": mn,
        "pdg_mn_minus_mp_mev": mn - mp,
        "pdg_beta_q_mev": mn - mp - me,
        "pdg_binding_ratio_mp_over_3q": mp / (2.0 * mu_q + md_q),
        "pdg_mp_over_me": mp / me,
        "em_proton_minus_neutron_unit": em_diff,
    }


def nucleon_quantum() -> dict[str, Any]:
    """Colourless baryon construction, light charges, isospin seesaw w(), pi0 anomaly count, and walk scale."""
    sl = S.all_slots()
    p_bar = hadrons.baryon(*hadrons.UP_UP_DOWN)
    n_bar = hadrons.baryon(*hadrons.UP_DOWN_DOWN)
    q_p_bar = hadrons.baryon_charge(*hadrons.UP_UP_DOWN)
    q_n_bar = hadrons.baryon_charge(*hadrons.UP_DOWN_DOWN)
    charges_ok = (
        q_p_bar == 1
        and q_n_bar == 0
        and all(light.light_charge(S.proton(k)) == 1 for k in sl)
        and all(light.light_charge(S.neutron(k)) == 0 for k in sl)
        and len(p_bar) == 3
        and len(n_bar) == 3
    )
    w_ok = all(S.proton(k) + S.w() == S.neutron(k) for k in sl)
    mn_avg = few_body.nucleon_rest_energy()
    kappa, u_over_c = few_body.walk_scale(mn_avg)
    return {
        "charges_match_light": charges_ok,
        "w_trades_all_slots": w_ok,
        "loop_sign": S.loop_sign(),
        "pi0_count": hadrons.pi0_count(),
        "mN_mev": mn_avg,
        "kappa_mev": kappa,
        "u_over_compton": u_over_c,
    }


def nucleon_statistical(temps_mev: tuple[float, ...] = (0.5, 1.0, 2.0)) -> dict[str, Any]:
    """Slot/triple microstate counts and thermal n/p equilibrium ratio via Jaynes (e^{-E/T} put in)."""
    sl = S.all_slots()
    n_p = len(S.quark_triples(sl[0], "p"))
    n_n = len(S.quark_triples(sl[0], "n"))
    dm = PM.mass("S017").value - PM.mass("S016").value
    ratios = []
    for t_val in temps_mev:
        ens = information.maxent_at_eps([0.0, dm], eps=float(t_val) * math.log(2.0))
        probs = ens["probs"]
        ratios.append((float(t_val), probs[1] / probs[0], math.exp(-dm / float(t_val))))
    return {
        "slot_count": len(sl),
        "slot_entropy_bits": math.log2(len(sl)),
        "triple_counts": (n_p, n_n),
        "thermal_np_ratios": ratios,
    }


def nucleon_newtonian() -> dict[str, Any]:
    """SymPy slow limit E = m_N + p^2/(2 m_N), reduced mass, and two-nucleon FCC raster binding threshold."""
    import sympy as sp

    m, p = sp.symbols("m p", positive=True)
    e_rel = sp.sqrt(m ** 2 + p ** 2)
    sympy_slow_ok = sp.simplify(sp.series(e_rel, p, 0, 4).removeO() - (m + p ** 2 / (2 * m))) == 0

    mp = PM.mass("S016").value
    mn = PM.mass("S017").value
    mu_np = (mp * mn) / (mp + mn)

    x_d = 0.88
    x_c = few_body.threshold(R2=162)
    x_singlet = x_d * spin_isospin.pull_per_pair(2, 2) / spin_isospin.pull_per_pair(2, 1)
    a_np = few_body.scattering_length(x_d, 400)
    pp_sign = exchange.interaction(1.0, 1.0, k=1)
    return {
        "sympy_slow_ok": sympy_slow_ok,
        "pdg_mp_mev": mp,
        "pdg_reduced_mass_mev": mu_np,
        "pn_bound": x_d > x_c and few_body.gain(2, x_d, 162) > 0.0,
        "pn_scattering_length_u": a_np,
        "pp_nn_below_threshold": x_singlet < x_c,
        "pp_exchange_sign": pp_sign,
    }
