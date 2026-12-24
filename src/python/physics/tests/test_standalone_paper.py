"""The standalone paper's numbers are the package's (paper/standalone/ticks-to-the-standard-model).

The paper types its numbers. Each one here is computed from the package or read from the data modules, written the way the
paper prints it, and looked for in the paper: a change of the central equation or of a measured value turns this red until
the text is rewritten. Nothing is a target of physics here; those are the chapters the paper's marks name.

  1. energy, momentum, mass and speed of the six kinds of matter, and the electron's and the up quark's by hand;
  2. the angles, and the quadratic whose roots are the even and the odd ticks;
  3. the three numbers of electron, quarks, proton and neutron, and that the quarks add up;
  4. the muon and the tau from the electron, against the Particle Data Group;
  5. the four quark ratios, the relation without the stretch, and the stretch the measured ratios ask for;
  6. the W and the Z.
"""
from __future__ import annotations

import math
import os
import re
from fractions import Fraction

from physics.math import alphabet
from physics.tests.targets import run_module

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
NAME = "ticks-to-the-standard-model"
KINDS = ("quark doublet", "right down quark", "lepton doublet", "right up quark", "X", "right electron")
RATIOS = {"s/d": "$m_s/m_d$", "b/s": "$m_b/m_s$", "c/u": "$m_c/m_u$", "t/c": "$m_t/m_c$"}


def _text() -> str:
    """the paper with its shared sections (paper/common, one text for the standalone paper and the four levels) in place"""
    folder = os.path.join(ROOT, "paper", "standalone", NAME)

    def read(path: str) -> str:
        with open(path, encoding="utf-8") as f:
            return re.sub(r"\\input\{([^}]+)\}", lambda m: read(os.path.join(folder, m.group(1) + ".tex")), f.read())
    return read(os.path.join(folder, NAME + ".tex"))


def _squeezed(s: str) -> str:
    return re.sub(r"\\[,;]|\s|~", "", s)


def _printed(*wanted: str) -> None:
    text = _squeezed(_text())
    missing = [w for w in wanted if _squeezed(w) not in text]
    assert not missing, f"the package says {missing}, the paper does not"


def _frac(x: Fraction, how: str = r"\tfrac") -> str:
    if x.denominator == 1:
        return str(x.numerator)
    a, b = str(x.numerator), str(x.denominator)
    return how + (a + b if len(a + b) == 2 else (a if len(a) == 1 else "{" + a + "}") + "{" + b + "}")


def _row(cells) -> str:
    return "&".join(cells) + r"\\"


# ------------------------------------------------------------------------------------------------ 1, 2: energy and angle

def test_the_six_kinds_of_matter() -> None:
    from physics.observer.particles import one_dictionary as OD
    rows = [OD.table()[k] for k in KINDS]                                   # (n, two-gon, triangle, pentagon, E, p, m^2, roots)
    assert [r[0] for r in rows] == list(range(1, len(KINDS) + 1))
    speeds = [Fraction(r[5]) / r[4] for r in rows]
    speed_cells = [f"${_frac(v)}$" if v else "0" for v in speeds]
    _printed("$E$ &" + _row(str(r[4]) for r in rows), "$p$ &" + _row(str(r[5]) for r in rows),
             "$m^2$ &" + _row(str(r[6]) for r in rows), "$v$ &" + _row(speed_cells))


def test_the_electron_and_the_up_quark_by_hand() -> None:
    from physics.observer.particles import day_and_height as DH
    from physics.observer.particles import one_formula as F
    for sector in ("leptons", "up"):
        E, p = map(int, F.energy_momentum(sector))
        assert (E, p) == F.counted(sector)
        body = DH._bodies(sector)[0]
        assert (F.energy_from_charges(body), abs(F.momentum_from_charges(body))) == (E, p)
        _printed(f"{E}^2 = {p}^2 + {E * E - p * p}")


def test_the_angles_and_the_quadratic() -> None:
    from physics.observer.particles import one_formula as F
    E, p = F.counted("leptons")
    even, odd = (E + p) // 2, (E - p) // 2
    _printed(rf"\frac{{{E * E - p * p}}}{{4\cdot {E}^2}} = {_frac(F.phase('leptons'), chr(92) + 'frac')}",
             rf"x^2 - {E}x + {even * odd} = (x - {even})(x - {odd})",
             rf"\delta_d = {_frac(F.phase('down'), chr(92) + 'frac')}")
    E, p = F.counted("up")
    x = F.phase("up")
    _printed(rf"\delta_u = \frac{{{E * E - p * p}}}{{4\cdot {E}^2}} = \frac{{{x.numerator}}}{{{x.denominator}}}")


def test_the_cubic_has_the_three_generations() -> None:
    """y^3 - 3 y^2 + 3/2 y + 1/2 = cos(3 delta)/sqrt2 at y = 1 + sqrt2 cos(delta + k/3 of a turn), as printed"""
    from physics.observer.particles import one_formula as F
    _printed(r"y^3 - 3y^2 + \tfrac32\,y + \tfrac12 = \tfrac{1}{\sqrt2}\cos 3\delta")
    for sector in ("leptons", "up"):
        d = float(F.phase(sector))
        for k in range(3):
            y = 1 + math.sqrt(2) * math.cos(d + alphabet.turn() * k / 3)
            assert abs(y ** 3 - 3 * y ** 2 + 1.5 * y + 0.5 - math.cos(3 * d) / math.sqrt(2)) < 1e-12


def test_the_one_line_for_all_charged_matter() -> None:
    """the printed line, with two mirrors for the heaviest up quark and one for the rest, is the central equation"""
    from physics.observer.particles import one_formula as F
    _printed(r"m^2 = \frac{A^2}{128}", r"\cos\big(j\pi + (2j-1)\delta\big)", r"\sqrt2^{\,j}\cos\!\big(\delta + \tfrac{2\pi k}{3}\big)")
    for sector in ("leptons", "down", "up"):
        d, out = float(F.phase(sector)), []
        for k in range(3):
            j = 2 if sector == "up" and k == 0 else 1
            out.append(math.sqrt((1 + math.cos(j * alphabet.half_turn() + (2 * j - 1) * d)) / 128)
                       * (1 + math.sqrt(2) ** j * math.cos(d + alphabet.turn() * k / 3)) ** 2)
        assert max(abs(a / b - 1) for a, b in zip(sorted(out), F.masses(sector))) < 1e-9


# ------------------------------------------------------------------------------------------------ 3: one, one, one

def test_the_electrons_thirty_numbers() -> None:
    """The figure's thirty numbers are an electron's own bits, both halves together, with the tick counted from nought:
    g_t = <tick^t a, theta>, so that the sums on even and on odd ticks give its charges (Y -3/2, T3 -1/2); and the text's
    p_+ and p_- are the sums of their squares (24 Dec: the figure had begun one tick late, even and odd exchanged)."""
    import numpy as np
    from physics.machine.tick import tick_matrix
    from physics.math.e8 import CARTAN, THETA
    from physics.observer.particles.own_halves import fused
    text = _text()
    fig = text[text.index("the thirty numbers are these"):text.index("odd ticks: squares add to")]
    drawn = {int(m[1]): int(m[2]) for m in re.finditer(r"at \((\d+),-?[\d.]+\) \{\$(-?\d)\$\}", fig)}
    form, w = np.array(CARTAN) @ np.array(THETA), np.array(tick_matrix())
    bodies = []
    for v in fused("leptons"):
        x, bits = np.array(v), []
        for _ in range(30):
            bits.append(int(x @ form))
            x = w @ x
        bodies.append(bits)
    got = [drawn[t] for t in range(30)]
    assert got in bodies, (got, bodies)
    even, odd = sum(g * g for g in got[0::2]), sum(g * g for g in got[1::2])
    for want in (rf"$p_+ = {even}$ and $p_- = {odd}$", rf"even ticks: squares add to {even}", rf"odd ticks: squares add to {odd}"):
        assert want in text, want


def test_the_three_numbers() -> None:
    from physics.observer.particles import steady_and_turning as ST
    from physics.observer.particles import three_arms as TA
    up, down = (-2, 0, 0), (1, 1, -1)
    for name, three, charge in (("leptons", (1, 1, 1), "-1"), ("up", up, r"+\tfrac23"), ("down", down, r"-\tfrac13")):
        assert three in ST.beats(name)
        mean = -Fraction(sum(three), len(three))
        assert charge == ("+" if mean > 0 else "-") + _frac(abs(mean))
        _printed(_row([*(f"${x}$" for x in three), f"${charge}$"]))
    proton = tuple(map(sum, zip(up, (0, -2, 0), down)))
    assert TA.whole_on_three_ticks("proton") == {proton} and TA.whole_on_three_ticks("neutron") == {(0, 0, 0)}
    assert ST.quarks_add_up_to_the_proton() and TA.left_of_the_decay() == {(0, 0, 0)}
    _printed("proton &" + _row(f"${x}$" for x in proton))


# ------------------------------------------------------------------------------------------------ 4, 5, 6: against the measured

def test_the_muon_and_the_tau() -> None:
    from physics.data import pdg
    from physics.observer.particles import one_formula as F
    e, mu, tau = (pdg.mass(x) for x in ("S003", "S004", "S035"))
    m = F.masses("leptons")
    ours = [e.value * x / m[0] for x in m[1:]]
    _printed(f"muon & ${ours[0]:.4f}$ MeV & ${mu.value:.7f}", f"tau & ${ours[1]:.3f}$ MeV & ${tau.value:.2f}")
    # both misses in one unit, 10^-5, against the values as the PDG publishes them and the paper prints them: the tau is
    # 1776.93 there and 1776.9325 in the PDG's file of all values, against which the miss is 3.0 and not 3.1
    for x, y in zip(ours, (round(mu.value, 7), round(tau.value, 2))):
        _printed(rf"${abs(x / y - 1) * 1e5:.1f}\times10^{{-5}}$")
    assert abs(ours[1] - tau.value) <= tau.error_positive                    # "within its measured error"
    _printed("about 450 standard errors")
    assert round((ours[0] - mu.value) / mu.error_positive, -1) == 450


def test_the_quark_ratios() -> None:
    from physics.observer.particles import boost_of_the_wheel as BW
    from physics.observer.particles import day_and_height as DH
    for name, tex in RATIOS.items():
        sector, over, under = DH.RATIOS[name]
        m, (value, error) = BW.masses(sector), DH._measured(name)
        ours = m[over] / m[under]
        row = next(line for line in _text().splitlines() if line.startswith(tex))
        cells = [float(x) for x in re.findall(r"[-+]?\d+(?:\.\d+)?", row.replace("+", ""))][-4:]
        digits = [len(x.partition(".")[2]) for x in re.findall(r"\d+(?:\.\d+)?", row)][-4:]
        wanted = (ours, value, error, 100 * (ours / value - 1))
        assert cells == [round(w, d) for w, d in zip(wanted, digits)], (row, wanted)


def test_the_relation_without_the_stretch_and_the_stretch_asked_for() -> None:
    from physics.observer.particles import boost_of_the_wheel as BW
    from physics.observer.particles import day_and_height as DH
    from physics.observer.particles import extended_koide as EK
    (sd, dsd), (bs, dbs) = DH._measured("s/d"), DH._measured("b/s")
    e, mu, tau = EK.measured("leptons")
    over = tau ** 2 / (e * mu) / (sd * bs ** 2)
    _printed(rf"${over:.3f} \pm {over * math.hypot(dsd / sd, 2 * dbs / bs):.3f}$")
    asked = {n: 1 / BW.asked(n)[0] for n in RATIOS}
    assert {f"{asked[n]:.1f}" for n in ("s/d", "b/s")} == {"3.2"}
    _printed("close to $3.2$", r"= 1,\ 3,\ \tfrac32")
    assert [1 / BW.share(s) for s in ("leptons", "down", "up")] == [1, 3, Fraction(3, 2)]
    more = {n: round(100 * (asked[n] * float(BW.share(DH.RATIOS[n][0])) - 1)) for n in RATIOS}
    assert {more["s/d"], more["b/s"]} <= {7, 8} and sorted((more["c/u"], more["t/c"])) == [2, 6], more


def test_the_w_and_the_z() -> None:
    from physics.data import pdg
    from physics.observer.particles import by_the_clocks as BC
    m2 = BC.carriers_by_the_clocks()
    assert m2["photon"] == m2["gluon"] == 0
    _printed(rf"\frac{{m_W^2}}{{m_Z^2}} = \frac{{5}}{{8}}".replace("{5}{8}", "58"))
    assert m2["W"] / m2["Z"] == Fraction(5, 8)
    _printed(f"${(pdg.mass('S043').value / pdg.mass('S044').value) ** 2:.3f}$")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
