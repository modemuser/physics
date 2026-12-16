"""One complex time: the thread through the machine, the modem and the observer.

One step, U(z) = exp(-z H), for a complex time z = |z| e^{i theta} on the four links' net (the same H as physics.data.nist:
the walk's own dispersion arccos(cos m cos q1 cos q2 cos q3) - m, plus the potential V). The angle theta is how the
thread is read:

  theta = 0       real time, the machine's reading: exp(-tau H) is the walkers' count with the Boltzmann weight
                  exp(-dtau V) at every step (Feynman-Kac; computed here as the walkers' mean, deterministically).
                  Started from anything positive it settles on the ground state, 1s; its decay rate is the energy.
  theta = pi/2    the quarter turn, the observer's reading: exp(-i t H) is Schroedinger's evolution, a stream of
                  phases. Demodulated at a frequency E ("tuned afterwards", as an SDR tunes a recorded IQ stream) it
                  returns the state of energy E. The frequency the observer tunes to is the decay rate the machine counts.
  theta = pi      the half turn, e^{i pi} = -1: the sign. On the net it is inversion x -> -x, which is where the -1 of
                  E8's Weyl group (a -> -a) lands under the linear projection to the links. H commutes with it, so the
                  thread carries the sign at every angle: a signed start (the pair {a, -a}: + at x, - at -x) settles on
                  2p, the ground state of the odd sector; an unsigned start settles on 1s.

The machine's own synchronization is the tick's turns, rational fractions of a turn (tick_turns: 0, 1/2, 1/3, 1/5, 2/5
and their opposites, the parts b, u2, the clock plane and the two five-fold planes); the observer's is a continuous angle.

Shows (computed; tests in tests/test_thread.py): the three readings above on the net, against physics.data.nist's own
eigenstates. Does NOT show: where V comes from (here the put-in Coulomb kernel of physics.data.nist; the walk's own Green's
function is the candidate, run 2262), nor (until run 2327) why the observer's angle is a quarter turn: only theta = +-pi/2 keeps the total the observer
reads (angles_that_keep_the_total), given that total is the sum of squares (the Born rule, found in run 2328: observer.quantum.born). Given H, the three readings are
guaranteed by mathematics (one analytic function of z); what the module adds is that one object, read at three angles,
stands in for three borrowed methods (Feynman-Kac, Schroedinger, the sign of a node).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.observer.atoms import on_the_net
from physics.math import e8
from physics.modem import screen
from physics.machine import tick

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)

Vec = NDArray[np.complex128]


def norm(psi: Vec) -> float:
    """|psi|."""
    return math.sqrt(float(np.vdot(psi, psi).real))


def turn(theta: float) -> complex:
    """e^{i theta}: the direction of complex time (0 the machine, pi/2 the observer, pi the sign)."""
    return math.cos(theta) + alphabet.i() * math.sin(theta)        # Euler, with the chronon's i


def apply_h(net: on_the_net.NetHamiltonian, psi: Vec) -> Vec:
    """H psi for a complex vector (H is real symmetric, so a real psi has a real H psi: its imaginary part is not sent)."""
    I = alphabet.i()  # the chronon's i
    re = net.matvec(np.ascontiguousarray(psi.real))
    if not psi.imag.any():
        return re.astype(np.complex128)
    im = net.matvec(np.ascontiguousarray(psi.imag))
    return (re + I * im).astype(np.complex128)


def step(net: on_the_net.NetHamiltonian, z: complex, psi: Vec, krylov: int | None = None) -> Vec:
    """U(z) psi = exp(-z H) psi, by a Lanczos (Krylov) step with full reorthogonalization (dimension: config thread_krylov)."""
    krylov = int(config.get("thread_krylov")) if krylov is None else int(krylov)
    n = psi.shape[0]
    beta0 = norm(psi)
    if beta0 == 0.0:
        return psi.copy()
    basis = np.zeros((krylov, n), dtype=np.complex128)
    basis_conj = np.zeros((krylov, n), dtype=np.complex128)     # kept beside the basis, not conjugated anew each step
    alphas: list[float] = []
    betas: list[float] = []
    q = psi / beta0
    q_prev = np.zeros(n, dtype=np.complex128)
    b = 0.0
    for j in range(krylov):
        basis[j] = q
        basis_conj[j] = q.conj()
        w = apply_h(net, q) - b * q_prev
        a = float(np.vdot(q, w).real)
        w = w - a * q
        w = w - basis[: j + 1].T @ (basis_conj[: j + 1] @ w)
        alphas.append(a)
        b = norm(w)
        if b < 1e-12 or j == krylov - 1:
            break
        betas.append(b)
        q_prev, q = q, w / b
    m = len(alphas)
    t = np.zeros((m, m), dtype=np.float64)
    for j in range(m):
        t[j, j] = alphas[j]
        if j + 1 < m:
            t[j, j + 1] = t[j + 1, j] = betas[j]
    ev, vecs = np.linalg.eigh(t)
    coef = vecs @ (np.exp(-z * ev) * vecs[0, :])
    return (beta0 * (basis[:m].T @ coef)).astype(np.complex128)


def energy(net: on_the_net.NetHamiltonian, psi: Vec) -> float:
    """<psi|H|psi> / <psi|psi>."""
    return float(np.vdot(psi, apply_h(net, psi)).real / np.vdot(psi, psi).real)


def delta(net: on_the_net.NetHamiltonian, site: tuple[int, int, int] = (0, 0, 0)) -> Vec:
    """All the weight at one site (a walker at one place)."""
    psi = np.zeros(len(net.v_pot), dtype=np.complex128)
    psi[site_index(net, site)] = 1.0
    return psi


def signed_pair(net: on_the_net.NetHamiltonian, site: tuple[int, int, int] = (1, 1, 1)) -> Vec:
    """A + walker at x and a - walker at -x: the pair {a, -a} on the net (odd under inversion)."""
    return delta(net, site) - delta(net, (-site[0], -site[1], -site[2]))


def site_index(net: on_the_net.NetHamiltonian, site: tuple[int, int, int]) -> int:
    w = [_wrap(net.L, c) for c in site]
    hit = np.nonzero((net.coords[:, 0] == w[0]) & (net.coords[:, 1] == w[1]) & (net.coords[:, 2] == w[2]))[0]
    if len(hit) == 0:
        raise ValueError(f"{site} is not a site of the BCC net (its coordinates must share one parity)")
    return int(hit[0])


def inversion(net: on_the_net.NetHamiltonian) -> NDArray[np.intp]:
    """The permutation of sites x -> -x (psi[inversion(net)] is the inverted state)."""
    idx = {(int(x), int(y), int(z)): i for i, (x, y, z) in enumerate(net.coords.tolist())}
    return np.array(
        [idx[(_wrap(net.L, -x), _wrap(net.L, -y), _wrap(net.L, -z))] for x, y, z in net.coords.tolist()], dtype=np.intp
    )


def _wrap(L: int, c: int) -> int:
    """The box's signed coordinate of c, in (-L/2, L/2] as physics.data.nist uses."""
    v = c % L
    return v - L if v > L // 2 else v


@dataclass
class Settled:
    psi: Vec            # normalized
    energy: float       # <H> of psi
    decay_rate: float   # -(1/dtau) ln(|U(dtau) psi| / |psi|) at the last step: the machine's count of the energy


def machine(
    net: on_the_net.NetHamiltonian,
    start: Vec,
    tau: float = 400.0,
    dtau: float = 5.0,
    krylov: int | None = None,
    sign: int | None = None,
) -> Settled:
    """theta = 0: run the thread in real time from `start` and let it settle (Feynman-Kac, the walkers' mean).

    sign = -1 or +1 carries the sign at every step (psi -> (psi + sign P psi) / 2). H never mixes the two sectors, but the
    even one grows faster by exp((E_odd - E_even) tau), so without carrying it any rounding falls back to 1s: the sign
    problem of diffusion Monte Carlo. The sign is not kept by the count alone; it has to be carried.
    """
    inv = inversion(net) if sign is not None else None
    psi = start / norm(start)
    rate = float("nan")
    for _ in range(int(round(tau / dtau))):
        if inv is not None and sign is not None:
            psi = 0.5 * (psi + sign * psi[inv])
            psi = psi / norm(psi)
        nxt = step(net, dtau + 0j, psi, krylov)
        nrm = norm(nxt)
        rate = -math.log(nrm) / dtau
        psi = nxt / nrm
    return Settled(psi, energy(net, psi), rate)


def observer(
    net: on_the_net.NetHamiltonian, start: Vec, tune_to: float, t_total: float = 400.0, dt: float = 2.0, krylov: int | None = None
) -> Vec:
    """theta = pi/2: the stream psi(s) = U(i s) start over a window of length t_total, demodulated at frequency tune_to
    (Hann window), referred to the window's centre; normalized.

    Time reversal: H is real, so a real start runs backwards as its conjugate runs forwards, psi(-s) = psi(s)^*. The
    Hann window is even about its centre, so the recording over -T/2 <= s <= T/2 is

        sum_s w(s) e^{i E s} psi(s) = w(0) psi(0) + sum_{s > 0} w(s) 2 Re(e^{i E s} psi(s)),

    a real state heard from half the window. The recording from 0 to T (observer_by_steps) is e^{i E T/2} U(i T/2)
    times it: the same on every energy shell. A complex start, or an odd number of steps, is recorded whole."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    n_steps = int(round(t_total / dt))
    if n_steps % 2 or start.imag.any():
        return observer_by_steps(net, start, tune_to, t_total, dt, krylov)
    half = n_steps // 2
    psi = start / norm(start)
    acc = psi.real.astype(np.complex128)                       # w(0) = 1: the centre of the window
    for k in range(1, half + 1):
        psi = step(net, I * dt, psi, krylov)
        s = k * dt
        w = 0.5 + 0.5 * math.cos(full_turn * k / n_steps)
        acc += 2.0 * w * ((math.cos(tune_to * s) + I * math.sin(tune_to * s)) * psi).real
    return acc / norm(acc)


def observer_by_steps(
    net: on_the_net.NetHamiltonian, start: Vec, tune_to: float, t_total: float, dt: float, krylov: int | None = None
) -> Vec:
    """theta = pi/2, the whole recording: psi(t) = U(i t) start for 0 <= t <= t_total, demodulated at frequency tune_to
    (Hann window), referred to the window's end; normalized."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    n_steps = int(round(t_total / dt))
    psi = start / norm(start)
    acc = np.zeros_like(psi)
    for k in range(n_steps + 1):
        t = k * dt
        w = 0.5 - 0.5 * math.cos(full_turn * k / n_steps)
        acc += w * (math.cos(tune_to * t) + I * math.sin(tune_to * t)) * psi
        if k < n_steps:
            psi = step(net, I * dt, psi, krylov)
    return acc / norm(acc)


def parity(net: on_the_net.NetHamiltonian, psi: Vec) -> float:
    """<psi|P|psi> for normalized psi: +1 even (no turn), -1 odd (the half turn e^{i pi})."""
    return float(np.vdot(psi, psi[inversion(net)]).real / np.vdot(psi, psi).real)


def links_close_under_the_sign() -> tuple[int, int]:
    """(roots whose image on the links flips with the root, roots): a -> -a gives m -> -m for all 240 (the projection is linear)."""
    ok = 0
    for r in e8.ROOTS:
        m_plus = screen.round_map(r)
        m_minus = screen.round_map(tuple(-x for x in r))
        ok += all(a == -b for a, b in zip(m_plus, m_minus))
    return ok, len(e8.ROOTS)


def tick_turns() -> dict[Fraction, int]:
    """The tick's eigen-angles as fractions of a turn (in (-1/2, 1/2]) with multiplicities: the machine's synchronization."""
    full_turn = alphabet.turn()
    w = np.asarray(tick.tick_matrix(), dtype=np.float64)
    out: dict[Fraction, int] = {}
    for lam in np.linalg.eigvals(w):
        f = Fraction(round(math.atan2(float(lam.imag), float(lam.real)) / full_turn * tick.DAY), tick.DAY)
        if f == Fraction(-1, 2):
            f = Fraction(1, 2)
        out[f] = out.get(f, 0) + 1
    return dict(sorted(out.items()))


# -- Why a quarter turn (run 2327) ---------------------------------------------------------------------------------

def total_rate(net: on_the_net.NetHamiltonian, theta: float, psi: Vec) -> float:
    """d/dtau |U(tau e^{i theta}) psi|^2 at tau = 0: -2 cos(theta) <psi|H|psi>. Zero for every psi iff cos theta = 0."""
    return -2.0 * math.cos(theta) * float(np.vdot(psi, apply_h(net, psi)).real)


def angles_that_keep_the_total(net: on_the_net.NetHamiltonian, n_angles: int = 24, tau: float = 0.5,
                               seed: int = 0) -> list[float]:
    """The angles theta (on a grid of n_angles) at which U(tau e^{i theta}) keeps the total of a random state: the
    quarter turns pi/2 and 3 pi/2 only."""
    I = alphabet.i()  # the chronon's i
    full_turn = alphabet.turn()
    rng = np.random.default_rng(seed)
    n = int(net.coords.shape[0])
    psi = (rng.normal(size=n) + I * rng.normal(size=n)).astype(np.complex128)
    keep: list[float] = []
    for k in range(n_angles):
        theta = full_turn * k / n_angles
        if abs(norm(step(net, tau * turn(theta), psi)) / norm(psi) - 1.0) < 1e-9:
            keep.append(theta)
    return keep


def tick_generator() -> NDArray[np.complex128]:
    """The machine's own step read as the observer reads it: the lifted tick S (orthogonal, order 30) is exp(-i H) with
    H Hermitian, its eigenvalues multiples of 2 pi/30; the step keeps the total, so its generator -i H is a Hermitian
    turned by a quarter."""
    import scipy.linalg as sla
    from physics.modem.screen import feynman
    s = np.asarray(feynman.tick(), dtype=np.float64)
    t, z = sla.schur(s.astype(np.complex128), output="complex")
    phi = np.angle(np.diag(t))
    h = -(z @ np.diag(phi) @ z.conj().T)
    return np.asarray(0.5 * (h + h.conj().T), dtype=np.complex128)
