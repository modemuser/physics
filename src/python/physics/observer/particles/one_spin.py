"""A mass joins two states of one spin (run 2948).

A carrier's m^2 is the quarter turns squared of the eight still turns, k^2, and it counted them wherever they led. Three of the W's
four lead onto weak doublets on places without matter: that is what a carrier takes up to have a mass (Higgs 1964). The fourth
leads onto the left electron, and by the same number the electron leads onto the W. The turn is that of the neutrinos' own three
mirrors, which joins the halves of up and charm quark. The Z's fourth leads onto the neutrino.

A join is one number from both its ends (Dirac 1930). In the electron's mass this one did not count, in the W's it did. It
counts in neither: a mass joins two states of one spin (Wigner 1939), and W and electron have one and one half. So

    W 3,    Z 24/5,    photon and gluons nought,    m_W^2/m_Z^2 = 5/8,

three quarters of what it was for both: by the clocks a carrier's m^2 = A^2 6/20 N.

MATTER's other quarter turns lead onto places without matter, where there is no particle to join; they count in no mass.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from collections.abc import Mapping
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ("law_mass_joins_one_spin",)
TOL = 1e-7


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


@mass_cache()
def _on_matter() -> np.ndarray:
    """one on the states of the three generations and their opposites, nought elsewhere"""
    from physics.math import counts
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import lifted_wheel as LW
    out = np.zeros(counts.DIMENSION)
    for r in FP._three_generations():
        out[LW._idx(r)] = out[LW._idx(tuple(-x for x in r))] = 1
    return out


@mass_cache()
def landings(name: str) -> tuple[Fraction, Fraction]:
    """the carrier's quarter turns squared over the eight: those that do not lead onto matter, and those that do"""
    from physics.observer.particles import neutral_mass as NM
    from physics.observer.particles import there_and_back as TB
    form, x, on = NM._forms()[1], TB.carriers()[name], _on_matter()[:, None]
    out = []
    for part in (1 - on, on):
        each = sum(np.einsum("ik,ij,jk->k", part * (t.k @ x), form, part * (t.k @ x)) for t in _st().turns())
        (one,) = {TB._fraction(v) for v in each}
        out.append(one)
    kept, struck = out
    assert kept + struck == sum((c[name] for c in _st()._carriers()), Fraction(0))
    return kept, struck


@mass_cache()
def carriers_squared() -> Mapping[str, Fraction]:
    """still_turns.carriers_squared without what leads onto matter; the X has its mass from the charge's turn"""
    return {n: landings(n)[0] if n in ("W", "Z", "photon", "gluon") else x for n, x in _st().carriers_squared().items()}


def kept_share() -> Fraction:
    """one for W and Z"""
    (one,) = {kept / (kept + struck) for kept, struck in map(landings, ("W", "Z"))}
    return one


# ------------------------------------------------------------------------------------------------ the turn between two spins

def _between() -> int:
    from physics.observer.particles import there_and_back as TB
    W, on = TB.carriers()["W"], _on_matter()[:, None]
    (i,) = [i for i, t in enumerate(_st().turns()) if np.abs(on * (t.k @ W)).max() > TOL]
    return i


def electron_and_w() -> tuple[float, float]:
    """the size of the electron's left still mode on the W, and of the W on it"""
    from physics.observer.particles import there_and_back as TB
    W, k = TB.carriers()["W"], _st().turns()[_between()].k
    W = W / np.linalg.norm(W, axis=0)
    e = _st()._modes("leptons")[0][:, 0]
    return float(np.linalg.norm(W.conj().T @ (k @ e))), float(np.linalg.norm(e.conj() @ (k @ W)))


def which_turn() -> set[str]:
    """whose mirrors it is made of, and whose halves it joins"""
    from physics.observer.particles import neutrino_mirror as N
    from physics.observer.particles import one_formula as F
    t = _st().turns()[_between()]
    out = {s for s in F.SECTORS if t.mirrors in _st()._joining(s)}
    return out | ({"neutrinos"} if set(t.mirrors) == set(map(tuple, N.neutrinos())) else set())


def matters_landings(sector: str) -> dict[str, int]:
    """the left still mode's quarter turns squared over the eight, by where they lead"""
    from physics.observer.particles import there_and_back as TB
    V, R = _st()._modes(sector)
    W = TB.carriers()["W"] / np.linalg.norm(TB.carriers()["W"], axis=0)
    out = {"own half": 0, "carrier": 0, "no particle": 0}
    for t in _st().turns():
        y = t.k @ V[:, 0]
        size, own, carrier = (float((np.abs(z) ** 2).sum()) for z in (y, R.conj().T @ y, W.conj().T @ y))
        elsewhere = float((np.abs(_on_matter() * y) ** 2).sum()) - own
        assert abs(elsewhere) < TOL                                         # on no other particle of matter
        out["own half"] += round(own)
        out["carrier"] += round(carrier)
        out["no particle"] += round(size - own - carrier)
    return out
