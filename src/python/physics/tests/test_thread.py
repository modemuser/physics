"""The thread (thread.py): one complex time, U(z) = exp(-z H), read at three angles on the four links' net.

    .venv/bin/python -m physics.tests.test_thread

Each test attaches one borrowed method to the one object, against physics.matter.atom's own eigenstates of the same H
(L = 32, a_B = 3: 1s, 2s and a clean 2p triplet). Given H these follow from mathematics; V is still the put-in kernel.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Any

import numpy as np

from physics.matter import atom
from physics.quantum import thread as th

SLOW: list[str] = ['test_observer_tunes_the_signed_stream_to_2p']

L, A_B = 32, 3.0


@lru_cache(maxsize=1)
def _net() -> atom.NetHamiltonian:
    return atom.net_hamiltonian(L=L, a_B=A_B, potential="coulomb")


@lru_cache(maxsize=1)
def _states() -> dict[str, Any]:
    return atom.net_atom_states(L=L, a_B=A_B, k=8, potential="coulomb")


@lru_cache(maxsize=1)
def _ground() -> th.Settled:
    return th.machine(_net(), th.delta(_net()))


@lru_cache(maxsize=1)
def _signed() -> th.Settled:
    return th.machine(_net(), th.signed_pair(_net()), sign=-1)


def _in_2p(psi: Any) -> float:
    return th.norm(np.asarray(np.asarray(_states()["psi_2p"]).conj() @ psi, dtype=np.complex128))


# ------------------------------------------------------------------------------------- the machine's synchronization

def test_the_tick_turns_by_rational_fractions_of_a_turn():
    """The tick's eigen-angles: 0, 1/2 (the half turn on u2), 1/3, 1/5, 2/5 and their opposites; order lcm = 30."""
    turns = th.tick_turns()
    assert set(turns) == {Fraction(0), Fraction(1, 2), Fraction(1, 3), Fraction(-1, 3),
                          Fraction(1, 5), Fraction(-1, 5), Fraction(2, 5), Fraction(-2, 5)}
    assert sum(turns.values()) == 8


# ------------------------------------------------------------------------------------- theta = 0: the machine's count

def test_machine_reading_settles_on_1s_and_counts_its_energy():
    """exp(-tau H) from one walker at the centre (Boltzmann at every step) settles on the net's 1s; decay rate = E_1s."""
    g, st = _ground(), _states()
    assert abs(np.vdot(st["psi_1s"], g.psi)) > 0.99999
    assert abs(g.decay_rate - st["energies_raw"][0]) < 1e-6
    assert abs(g.energy - st["energies_raw"][0]) < 1e-6


# ------------------------------------------------------------------------------------- theta = pi: the sign

def test_the_sign_of_e8_lands_on_the_links_as_inversion():
    """a -> -a (the -1 of E8's Weyl group) gives m -> -m for all 240 roots; on the net, P commutes with H and P^2 = 1."""
    assert th.links_close_under_the_sign() == (240, 240)
    net = _net()
    inv = th.inversion(net)
    x = np.random.default_rng(0).normal(size=len(net.v_pot))
    assert np.abs(net.matvec(x[inv]) - net.matvec(x)[inv]).max() < 1e-12
    assert (inv[inv] == np.arange(len(inv))).all()


def test_signed_pair_carried_settles_on_2p():
    """+ at x, - at -x, the sign carried at every step: settles in the 2p triplet, parity e^{i pi} = -1, energy E_2p."""
    s, st = _signed(), _states()
    assert _in_2p(s.psi) > 0.99999
    assert abs(th.parity(_net(), s.psi) + 1.0) < 1e-9
    assert abs(s.energy - st["energies_raw"][2]) < 1e-6


def test_without_carrying_the_sign_the_count_falls_to_1s():
    """The sign problem: H keeps the sectors apart, but the even one grows faster, so rounding alone ends at 1s."""
    s = th.machine(_net(), th.signed_pair(_net()))
    assert abs(np.vdot(_states()["psi_1s"], s.psi)) > 0.999 and _in_2p(s.psi) < 1e-3


# ------------------------------------------------------------------------------------- theta = pi/2: the observer

def test_observer_tuned_to_the_machines_rate_hears_1s():
    """exp(-i t H) from the same walker, demodulated at the machine's decay rate, returns 1s: one number, two readings."""
    phi = th.observer(_net(), th.delta(_net()), tune_to=_ground().decay_rate, t_total=400.0, dt=4.0)
    assert abs(np.vdot(_states()["psi_1s"], phi)) > 0.9999


def test_observer_tunes_the_signed_stream_to_2p():
    """The signed start's stream, tuned to the signed count's rate, returns 2p (SLOW: a longer recording)."""
    phi = th.observer(_net(), th.signed_pair(_net()), tune_to=_signed().decay_rate, t_total=1600.0, dt=4.0)
    assert _in_2p(phi) > 0.9999


def test_only_a_quarter_turn_keeps_the_total():
    """Run 2327: d/dtau |U(tau e^{i theta}) psi|^2 = -2 cos(theta) <H>, so of all readings of the one complex time only
    theta = pi/2 and 3 pi/2 keep the total (on a grid of 24 angles, on the atom's own net); theta = 0 settles."""
    import math
    net = _net()
    assert [round(a / math.pi, 9) for a in th.angles_that_keep_the_total(net)] == [0.5, 1.5]


def test_the_machines_step_is_read_at_the_quarter_turn():
    """The lifted tick S is orthogonal, S = exp(-i H) with H Hermitian and every eigenvalue a whole multiple of 2 pi/30;
    the inverse tick is exp(+i H): the two quarter turns are the two directions of time."""
    import math
    import numpy as np
    import scipy.linalg as sla
    from physics.particles import feynman
    s = np.asarray(feynman.tick(), dtype=np.float64)
    h = th.tick_generator()
    assert np.allclose(s @ s.T, np.eye(240)) and np.allclose(sla.expm(-1j * h), s, atol=1e-12)
    k = np.linalg.eigvalsh(h) / (2 * math.pi / 30)
    assert np.allclose(k, np.round(k), atol=1e-9)
    assert np.allclose(sla.expm(1j * h), s.T, atol=1e-12)


if __name__ == '__main__':
    import time
    for name, fn in sorted((n, f) for n, f in globals().items() if n.startswith('test_')):
        t0 = time.time()
        fn()
        print(f'ok  {name}  ({time.time() - t0:.1f} s)')
