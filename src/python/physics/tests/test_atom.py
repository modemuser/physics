"""The electron shells (atom.py) against NIST: the mirror of test_nucleus.

    .venv/bin/python -m physics.tests.test_atom

Three kinds, as in test_nucleus:
  data        the measured tables load and say what NIST says, with the error bars carried.
  holds       what the package gets right today, with the bound as a floor (the net atom of run 1933, its attraction put in).
  known gap   what the package does not reach today, written as a test that the gap is still there. When one fails,
              something got better: move it up to 'holds' with the measured error bar as its bound.
"""
from __future__ import annotations

import math

from .. import atom


# ------------------------------------------------------------------------------------------------ data

def test_hydrogen_ionization_energy_with_its_error_bar():
    v = atom.ionization_energies(0)[1][1]
    assert abs(v.x - 13.598434599702) < 1e-12 and abs(v.s - 1.2e-11) < 1e-13


def test_every_element_has_a_first_ionization_energy():
    ie = atom.ionization_energies(0)
    assert set(range(1, 105)) <= set(ie), sorted(set(range(1, 119)) - set(ie))


def test_shells_close_at_the_noble_gases():
    """Read from the data alone: after Z = 2, 10, 18, 36, 54, 86 the next element's ionization energy falls by more than half."""
    assert tuple(atom.closed_shells()) == atom.MEASURED_CLOSURES


def test_error_bars_exclude_bohr():
    """Hydrogen's B_2/B_1 is 1/4 only to 3e-6: Bohr's ladder lies many error bars away. Targets are set by the error bar."""
    v = atom.TARGETS[0].value()
    assert abs(v.x - 0.25) < 1e-5 and abs(v.pull(0.25)) > 5


def test_every_target_has_an_error_bar():
    for t in atom.TARGETS:
        v = t.value()
        assert v.s > 0 and math.isfinite(v.s) and v.s < 1e-6 * abs(v.x) + 1e-10, (t.id, v)


# ------------------------------------------------------------------------------------------------ holds (attraction put in)

_NET: list = []


def _net():
    if not _NET:
        _NET.extend(atom.net_atom(L=64, a_B=4.0))
    return _NET


def test_net_atom_shells_one_then_one_plus_three():
    """Hydrogen's first two shells on the BCC net: multiplicities 1; 1 + 3 (2s, then 2p three times): run 1933, CRY-1569."""
    assert [c for _, c in _net()[:3]] == [1, 1, 3]


def test_net_atom_2p_within_four_percent_of_a_quarter():
    """2p over the continuum's ground: 0.2416 at L = 64 (1/4 in the continuum; 0.2537 at L = 192 in run 1933)."""
    e2p = _net()[2][0]
    assert abs(e2p - 0.25) < 0.04 * 0.25, e2p


def test_net_atom_core_deepens_the_ground_by_half():
    """The net's finite core deepens the 1s: 1.5013 E1c at a_B = 4 (run 1933). A floor: if this moves, the port is wrong."""
    assert abs(_net()[0][0] - 1.5013) < 2e-3, _net()[0]


# ------------------------------------------------------------------------------------------------ known gaps

def test_gap_no_target_reached_from_the_structure():
    """All seven targets (hydrogen's ladder, fine structure, Lamb shift, He+, D, the scale) are open: no prediction yet."""
    open_ = [r[0] for r in atom.score() if r[4] is None]
    assert open_ == [t.id for t in atom.TARGETS], open_


def test_gap_shell_closures_not_yet_from_the_screen():
    try:
        atom.predicted_closures()
    except NotImplementedError:
        return
    raise AssertionError('predicted_closures now answers: compare with MEASURED_CLOSURES and move this up')


if __name__ == '__main__':
    import time
    for name, fn in sorted((n, f) for n, f in globals().items() if n.startswith('test_')):
        t0 = time.time()
        fn()
        print(f'ok  {name}  ({time.time() - t0:.1f} s)')
