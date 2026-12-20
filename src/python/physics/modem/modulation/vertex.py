"""A root carried round a ring by an element of order DAY: the ring's products and their frequencies (19 Dec).

This is the arithmetic under the principal vertex operator construction of affine E8 (Kac, Kazhdan, Lepowsky, Wilson
1981; formulas as in Olive, Turok, Underwood 1993, whose numbers are quoted) read on the package's two elements, the
fused clock c' = s_theta w (E8's Coxeter element, the published case) and the tick w.

For an element M of order h on the root lattice and two roots a, b:

    ring products      <M^p a, b>,  p = 0 .. h - 1                                  the exponents of OTU (5.3b)
    ring bin           K_N(a, b) = sum_p omega^(pN) <M^p a, b>,  omega = e^(2 pi i / h)
    eigenvector        M q(N) = omega^N q(N),  conj(q) . q = h
    component          a . q(N)

With M = sum_nu omega^nu P_nu and P_nu = q(nu) conj(q(nu))^T C / h on a simple eigenvalue, the ring sum picks
nu = -N, so K_N(a, b) = (a . q(N)) conj(b . q(N)) on a degree of M and 0 off it: OTU (5.3b) = (5.4). The degrees
(`twist_degrees`) are where the oscillators of the construction sit: E8's exponents for c', and 0; 15; 10, 20;
6, 12, 18, 24 for the tick.

A fusing (Dorey 1991; OTU (5.6)) is a place where M^p a + b is again a root, which for roots is exactly
<M^p a, b> = -1.

Nothing is put in: the elements come from machine.tick, the form from E8's Cartan matrix.
"""
from __future__ import annotations

import cmath

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math.counts import DAY
from physics.math.e8 import CARTAN, INDEX, Root, act, inner, matrix_order, orbits
from physics.modem.modulation import tick_sides

IntArray = NDArray[np.int64]
_C = np.asarray(CARTAN, dtype=float)


def twist_degrees(M: IntArray) -> tuple[int, ...]:
    """the degrees modulo DAY in which the construction twisted by M has an oscillator: the m with zeta^m an
    eigenvalue of M, sorted, with multiplicity (E8's exponents for its Coxeter element)"""
    return tick_sides.exponents(M)


def ring(M: IntArray, a: Root) -> tuple[Root, ...]:
    """a, M a, M^2 a, ... until it closes"""
    out, x = [Root(a)], act(M, Root(a))
    while x != out[0]:
        out.append(x)
        x = act(M, x)
    return tuple(out)


def ring_representatives(M: IntArray) -> tuple[Root, ...]:
    """one root of every ring of M on the 240 roots"""
    return tuple(r[0] for r in orbits(M))


def ring_products(M: IntArray, a: Root, b: Root) -> tuple[int, ...]:
    """<M^p a, b> for p = 0 .. order(M) - 1"""
    out, x = [], Root(a)
    for _ in range(matrix_order(M)):
        out.append(int(inner(x, b)))
        x = act(M, x)
    return tuple(out)


def ring_bin(M: IntArray, a: Root, b: Root, N: int) -> complex:
    """K_N(a, b) = sum_p omega^(pN) <M^p a, b>, omega one step of the order of M"""
    products = ring_products(M, a, b)
    step = alphabet.turn() / len(products)
    i = alphabet.i()
    return complex(sum(v * cmath.exp(i * step * p * N) for p, v in enumerate(products)))


def pairing(u: NDArray[np.complex128], v: NDArray[np.complex128]) -> complex:
    """conj(u) . v in E8's form"""
    return complex(np.conj(u) @ _C @ v)


def eigenvector(M: IntArray, N: int) -> NDArray[np.complex128]:
    """q(N): M q = zeta^N q with conj(q) . q = DAY, for a simple eigenvalue of M"""
    vals, vecs = np.linalg.eig(np.asarray(M, dtype=float))
    want = cmath.exp(alphabet.i() * alphabet.turn() * N / DAY)
    hits = [k for k, z in enumerate(vals) if abs(z - want) < 1e-7]
    assert len(hits) == 1, (N, len(hits))
    q = vecs[:, hits[0]].astype(np.complex128)
    return q * np.sqrt(DAY / pairing(q, q).real)


def component(a: Root, q: NDArray[np.complex128]) -> complex:
    """a . q in E8's form (linear in q)"""
    return complex(np.asarray(a, dtype=float) @ _C @ q)


def masses(M: IntArray) -> tuple[float, ...]:
    """|a . q(1)| for one root a of every ring, in the order of `ring_representatives`: the rings' radii on the
    plane where M turns by one step"""
    q = eigenvector(M, 1)
    return tuple(abs(component(a, q)) for a in ring_representatives(M))


def fusings(M: IntArray) -> tuple[tuple[Root, Root, int, Root], ...]:
    """(a, b, p, k): M^p a + b is a root, lying in the ring of the representative k"""
    reps = ring_representatives(M)
    home = {r: g for g in reps for r in ring(M, g)}
    out = []
    for a in reps:
        x = Root(a)
        for p in range(matrix_order(M)):
            for b in reps:
                s = Root(tuple(int(u + v) for u, v in zip(x, b)))
                if s in INDEX:
                    out.append((a, b, p, home[s]))
            x = act(M, x)
    return tuple(out)
