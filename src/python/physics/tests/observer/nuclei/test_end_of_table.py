"""Where the table of nuclei ends, what sticks to the last nucleus, and a ball of them (run 2712).

The chapter, as tests. The TARGETS first (measured, each a test that states the target; rule 14: a target the package
does not reach is an expected failure whose reason gives today's distance):

    oganesson-294 is seen (IAEA): the package's end lies at or beyond it, and the chart holds it
    the last bound isotopes of helium to neon, neutron side and proton side (IAEA: the decay modes of what was seen)
    the alpha energies of the heaviest chains, N above the last measured mass up to 177 (IAEA qa)
    polonium's jump of Q_alpha across 126 neutrons (IAEA qa)
    a ball of end nuclei at contact has NICER's radius at NICER's mass (PSR J0030+0451, data.nicer)

Then the package's own numbers (facts, pinned after the run saw them, with bands): the end by the count and the chart,
the separations at the last nucleus, fusing two of them, two touching, the crystal's density, and the prediction of a
jump of Q_alpha across 184.

Run:  PYTHONPATH=. python -m physics.tests.observer.nuclei.test_end_of_table
"""
from __future__ import annotations

import sys

from physics.data import iaea, nicer
from physics.observer.nuclei import end_of_table as EOT
from physics.tests.targets import expected_failure, run_module

ACROSS_184 = range(110, 123, 2)          # the even elements 110 to 122


# ================================================================================================ the targets

def test_target_oganesson_294_is_inside_the_end() -> None:
    """Target (IAEA): oganesson-294, Z = 118, N = 176, is seen; the package's end lies at or beyond it in Z, N and A,
    and the chart holds it as one nucleus (no proton, neutron or deuteron falls off)."""
    Z, N = EOT.heaviest_seen()
    assert (Z, N) in iaea.observed()
    assert max(z for z, _n in iaea.observed()) == Z
    end = EOT.end()
    assert end["Z_max"] >= Z and end["N_max"] >= N and end["A_max"] >= Z + N
    assert EOT.holds(Z, N)


def _neutron_drip_today() -> str:
    d = {Z: (EOT.neutron_border(Z), EOT.measured_neutron_drip(Z)) for Z in EOT.LIGHT_ELEMENTS}
    return ("chart border against the last bound isotope (IAEA decay modes), neutrons, He to Ne: "
            + ", ".join(f"Z={Z} {c}/{m}" for Z, (c, m) in d.items()))


@expected_failure(_neutron_drip_today)
def test_target_the_neutron_drip_of_helium_to_neon() -> None:
    """Target (IAEA): for helium to neon the chart's S_n = P(Z, N) - B(Z, N - 1) is positive at the last bound isotope
    seen (heaviest N whose ground state does not emit nucleons) and the chart holds nothing heavier: its neutron
    border is that isotope."""
    for Z in EOT.LIGHT_ELEMENTS:
        assert EOT.neutron_border(Z) == EOT.measured_neutron_drip(Z), Z


def _proton_drip_today() -> str:
    d = {Z: (EOT.proton_border(Z), EOT.measured_proton_drip(Z)) for Z in EOT.LIGHT_ELEMENTS[1:]}
    return ("chart's lightest held N against the lightest bound isotope (IAEA decay modes), Li to Ne: "
            + ", ".join(f"Z={Z} {c}/{m}" for Z, (c, m) in d.items()))


@expected_failure(_proton_drip_today)
def test_target_the_proton_drip_of_lithium_to_neon() -> None:
    """Target (IAEA): for lithium to neon (helium has no lighter element on the chart) the chart's S_p = P(Z, N) -
    B(Z - 1, N) is positive at the lightest bound isotope seen and negative one neutron lighter: its proton border is
    that isotope."""
    for Z in EOT.LIGHT_ELEMENTS[1:]:
        assert EOT.proton_border(Z) == EOT.measured_proton_drip(Z), Z


def _alpha_today() -> str:
    d = EOT.alpha_misses()
    worst = max(d, key=lambda k: abs(d[k]))
    mean = sum(d.values()) / len(d)
    mean_abs = sum(abs(v) for v in d.values()) / len(d)
    return (f"chart less IAEA on {len(d)} alpha energies (N {min(n for _z, n in d)} to {max(n for _z, n in d)}): mean "
            f"{mean:+.2f} MeV, mean miss {mean_abs:.2f}, largest {d[worst]:+.2f} at Z={worst[0]} N={worst[1]}")


@expected_failure(_alpha_today)
def test_target_the_alpha_energies_of_the_heaviest_chains() -> None:
    """Target (IAEA qa): for every nuclide with N above the last measured mass, up to 177, whose Q_alpha is given to
    better than 0.1 MeV, the chart's Q_alpha = B(Z - 2, N - 2) + B(He-4) - P(Z, N) is the measured one within 0.1 MeV."""
    d = EOT.alpha_misses()
    assert len(d) >= 40 and max(n for _z, n in d) == 177
    assert all(abs(v) < EOT.ALPHA_TOLERANCE for v in d.values()), d


def _polonium_today() -> str:
    chart, measured = EOT.polonium_jump()
    return f"Q_alpha(Po, N=128) - Q_alpha(Po, N=126): chart {chart:.2f} MeV, IAEA {measured:.2f} MeV"


@expected_failure(_polonium_today)
def test_target_polonium_jumps_across_126() -> None:
    """Target (IAEA qa): polonium's Q_alpha jumps from N = 126 to N = 128 (the parent with two neutrons past the
    closure decays onto it); the chart's jump is the measured one within 0.1 MeV."""
    chart, measured = EOT.polonium_jump()
    # tolerance: EOT.ALPHA_TOLERANCE (0.1 MeV), matching alpha_misses cutoff (IAEA qa quadrature error is 1.3e-4 MeV)
    assert abs(chart - measured) < EOT.ALPHA_TOLERANCE


def _ball_today() -> str:
    out = []
    for a in nicer.analyses():
        m, _mp, _mm = nicer.nicer(a, "mass")
        r, rp, rm = nicer.nicer(a, "equatorial_radius")
        out.append(f"{a}: ball {EOT.ball_radius(m):.1f} km at {m} suns, NICER {r} +{rp} -{rm}")
    return "; ".join(out)


@expected_failure(_ball_today)
def test_target_a_ball_of_end_nuclei_has_nicers_radius() -> None:
    """Target (NICER, PSR J0030+0451, two analyses): a uniform ball of the body-centred crystal of end nuclei at contact,
    of the pulsar's mass, has its radius within the credible interval. A first estimate: Newtonian, uniform, no
    pressure; the full star is the next run."""
    for a in nicer.analyses():
        m, _mp, _mm = nicer.nicer(a, "mass")
        r, rp, rm = nicer.nicer(a, "equatorial_radius")
        assert r - rm <= EOT.ball_radius(m) <= r + rp, a


# ================================================================================================ the package's own numbers

def test_the_count_ends_each_kind_at_the_roots() -> None:
    """By the count a kind fills the layers named by up to three of the eight places, closing at 184, and then the 56
    central roots named by none: beyond 240 of a kind no root is left."""
    assert EOT.count_layers_end() == 184
    assert EOT.count_capacity() == 240


def test_the_end_of_the_table() -> None:
    """The end (a fact of the package, run 2712): the count stops the neutrons at N_max = 240; the chart's push stops
    the protons where the proton border reaches the count's last neutron, Z_max = 146; A_max = 386 is the last
    nucleus, Z = 146, N = 240. Without the count the chart alone would hold nuclei to Z near 290."""
    end = EOT.end()
    assert (end["Z_max"], end["N_max"], end["A_max"]) == (146, 240, 386), end
    assert end["last"] == (146, 240)
    assert end["sets"] == {"N": "count", "Z": "chart at the count's N", "A": "both"}, end["sets"]


def test_what_sticks_to_the_last_nucleus() -> None:
    """At the last nucleus a proton, a neutron and a deuteron are held (S_p, S_n, S_d > 0); an alpha is not (S_alpha
    < 0: it goes by alpha decay, as every nucleus up there)."""
    s = EOT.separations(*EOT.end()["last"])
    assert s["S_p"] > 0 and s["S_n"] > 0 and s["S_d"] > 0, s
    assert s["S_alpha"] < 0, s


def test_two_end_nuclei_do_not_fuse() -> None:
    """Two end nuclei do not fuse: the count forbids 2N neutrons in one nucleus, and the chart, asked anyway, pays less
    for the one of 2A than for the two apart."""
    f = EOT.fusion(*EOT.end()["last"])
    assert not f["count_allows"]
    assert f["chart_gain"] < 0, f


def test_two_end_nuclei_touching_push_apart() -> None:
    """Two end nuclei side by side, touching on the raster with twelve neighbours, no root in common: the push between
    them (the raster's own spread of counts between two balls of pixels) is far larger than the pull (PAIR for each
    touching pair of helium-4 units across the contact): alone they do not stick."""
    t = EOT.touching(*EOT.end()["last"])
    assert t["contacts"] >= 1
    assert t["push"] > 10 * t["pull"] > 0, t


def test_the_crystal_at_contact() -> None:
    """A body-centred crystal of nuclei at contact, radius R = sqrt(5/3) r_ch A^(1/3) / A_ref^(1/3) read from the
    heaviest IAEA charge radius: its density does not depend on A, and is the body-centred packing pi sqrt3 / 8 of
    one nucleus's own."""
    a, b = EOT.crystal_density(100), EOT.crystal_density(EOT.end()["A_max"])
    assert abs(a / b - 1) < 1e-12
    assert abs(a / EOT.nuclear_density(100) - EOT.BCC_PACKING) < 1e-12
    assert 1.4e17 < a < 1.7e17, a


def test_prediction_q_alpha_jumps_across_184() -> None:
    """A prediction, not a target (nothing measured reaches 184): on the chart, for the even elements 110 to 122,
    Q_alpha rises from N = 184 to N = 186 (the parent two neutrons past the closure decays onto it, as polonium's
    across 126) and that step is the largest of the two-neutron steps from N = 176 to 192, everywhere else falling or
    flat: a jump of 0.4 to 2.7 MeV (run 2712), against the chart's 3.2 and the measured 3.5 for polonium."""
    c = EOT.count_layers_end()
    for Z in ACROSS_184:
        steps = {n: EOT.alpha_jump(Z, n) for n in range(c - 8, c + 8, 2)}
        assert max(steps, key=steps.get) == c, (Z, steps)
        assert 0.3 < steps[c] < 3.0, (Z, steps[c])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
