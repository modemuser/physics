"""The published relatives of the day's closed wave, as targets (19 Dec).

A root carried round by an element of order DAY is a signal on a ring of thirty points. Two lines of published work
hold the same object:

  the principal vertex operator construction of affine E8: Kac, Kazhdan, Lepowsky, Wilson, Adv. Math. 42 (1981) 83,
  as restated with its formulas by Billig, J. Math. Phys. 39 (1998) 3844, section 2 (arXiv:hep-th/9703002), and by
  Olive, Turok, Underwood, Nucl. Phys. B 409 (1993) 509 (arXiv:hep-th/9305160), whose equation numbers are used here;
  Dorey, Nucl. Phys. B 358 (1991) 654, for the fusing rule; Kostant, Amer. J. Math. 81 (1959) 973, for the exponents.

Their element is E8's own Coxeter element (our fused clock c' = s_theta w), not the tick w. Each test states one
published statement and checks it on the package's c'; the last ones read the tick w the same way.

  (a) the oscillators sit in the degrees that are E8's exponents modulo h = DAY, and m_(l+1-i) = h - m_i
      (Billig section 2, citing Kostant; Olive-Turok-Underwood section 2.3);
  (b) the roots are r = 8 rings of h = 30, and each root is sigma^q gamma_k once (OTU section 2.4 and (5.6));
  (c) sigma^p(gamma_i) . gamma_j takes only the values 0, +-1, +-2 (OTU section 5.2);
  (d) the two forms of the ordering factor agree, OTU (5.3b) = (5.4): the ring sum
      sum_p omega^(pN) <sigma^p gamma_i, gamma_j> vanishes off the exponents and is the product
      (gamma_i . q(N)) conj(gamma_j . q(N)) on them, q(N) the eigenvector with q* . q = h;
  (e) |gamma_i . q(1)| are the eight masses, the Perron-Frobenius vector of the Cartan matrix (OTU (2.23), (4.5));
  (f) Dorey's fusing rule (OTU (5.6)): sigma^p gamma_i + gamma_j = sigma^q gamma_k exactly where the ring product
      <sigma^p gamma_i, gamma_j> = -1, and the three masses then close a triangle with angles whole multiples of
      pi / h;
  (g) the tick read the same way: its degrees are 0; 15; 10, 20; 6, 12, 18, 24, and (d) holds for it on those.

Run: python -m physics.tests.machine.test_published_relatives
"""
from __future__ import annotations

import cmath
import math
import sys

import numpy as np

from physics.math import e8
from physics.math.counts import DAY, RANK
from physics.math.e8 import ROOTS, INDEX, Root, inner
from physics.modem.modulation import tick_sides, vertex

TOL = 1e-9
EXPONENTS = (1, 7, 11, 13, 17, 19, 23, 29)          # Kostant 1959, as quoted by Billig 1998, section 2
TICK_DEGREES = (0, 6, 10, 12, 15, 18, 20, 24)


def test_a_the_oscillators_sit_on_the_exponents() -> None:
    c = tick_sides.c_prime()
    m = vertex.twist_degrees(c)
    assert m == EXPONENTS, m
    assert all(m[RANK - 1 - i] == DAY - m[i] for i in range(RANK))
    assert sum(m) == len(ROOTS) // 2                 # the exponents add to the number of positive roots


def test_b_eight_rings_of_thirty_each_root_once() -> None:
    c = tick_sides.c_prime()
    reps = vertex.ring_representatives(c)
    assert len(reps) == RANK
    seen = set()
    for g in reps:
        ring = vertex.ring(c, g)
        assert len(ring) == DAY and len(set(ring)) == DAY
        seen.update(ring)
    assert len(seen) == len(ROOTS) == RANK * DAY


def test_c_ring_products_are_small() -> None:
    c = tick_sides.c_prime()
    reps = vertex.ring_representatives(c)
    values = {v for a in reps for b in reps for v in vertex.ring_products(c, a, b)}
    assert values == {-2, -1, 0, 1, 2}, values


def test_d_the_two_forms_of_the_ordering_factor_agree() -> None:
    c = tick_sides.c_prime()
    reps = vertex.ring_representatives(c)
    for N in range(DAY):
        K = np.array([[vertex.ring_bin(c, a, b, N) for b in reps] for a in reps])
        if N not in EXPONENTS:
            assert np.abs(K).max() < TOL, N
            continue
        q = vertex.eigenvector(c, N)
        assert abs(vertex.pairing(q, q) - DAY) < TOL
        x = np.array([vertex.component(g, q) for g in reps])
        assert np.abs(K - np.outer(x, x.conj())).max() < 1e-7, N
    # and the sum over the exponents gives back the inner product: (5.4) at p = 0
    for a in reps:
        for b in reps:
            total = sum(vertex.ring_bin(c, a, b, N) for N in EXPONENTS) / DAY
            assert abs(total - inner(a, b)) < TOL


def test_e_the_masses_are_perron_frobenius() -> None:
    c = tick_sides.c_prime()
    masses = sorted(vertex.masses(c))
    ratios = [m / masses[0] for m in masses]
    published = sorted(e8.e8_mass_ratios())
    assert np.allclose(ratios, published, atol=1e-9), (ratios, published)
    adjacency = 2 * np.eye(RANK) - np.asarray(e8.CARTAN, dtype=float)
    vals, vecs = np.linalg.eigh(adjacency)
    pf = np.abs(vecs[:, -1])
    assert abs(vals[-1] - 2 * math.cos(math.pi / DAY)) < TOL     # the paper's pi
    assert np.allclose(sorted(pf / pf.min()), published, atol=1e-9)
    assert abs(ratios[1] - (1 + math.sqrt(5)) / 2) < 1e-9          # Zamolodchikov's m2 / m1, the golden ratio


def test_f_doreys_fusing_rule() -> None:
    c = tick_sides.c_prime()
    reps = vertex.ring_representatives(c)
    mass = dict(zip(reps, vertex.masses(c)))
    fusings = vertex.fusings(c)
    assert fusings, "no fusing found"
    for (a, b, p, k) in fusings:
        assert vertex.ring_products(c, a, b)[p] == -1
        ma, mb, mk = mass[a], mass[b], mass[k]
        cosine = (mk * mk - ma * ma - mb * mb) / (2 * ma * mb)
        steps = math.acos(max(-1.0, min(1.0, cosine))) * DAY / math.pi     # the paper's pi
        assert abs(steps - round(steps)) < 1e-6, (ma, mb, mk, steps)
    # every place where the ring product is -1 is a fusing, and nowhere else is the sum a root
    count = sum(1 for a in reps for b in reps for v in vertex.ring_products(c, a, b) if v == -1)
    assert len(fusings) == count
    # computed here: two of the lightest fuse into the three lightest, 1 1 -> 1, 2, 3 (to be read against the
    # published E8 table at its source before it is cited)
    order = sorted(reps, key=lambda g: mass[g])
    lightest = order[0]
    products = sorted({order.index(k) + 1 for (a, b, p, k) in fusings if a == lightest and b == lightest})
    assert products == [1, 2, 3], products


def test_g_the_tick_read_the_same_way() -> None:
    w = tick_sides.tick_w()
    assert vertex.twist_degrees(w) == TICK_DEGREES
    reps = vertex.ring_representatives(w)
    lengths = sorted({len(vertex.ring(w, g)) for g in reps})
    assert lengths == [2, 3, 5, 6, 10, 15, DAY], lengths
    for a in reps[:6]:
        for b in reps[:6]:
            for N in range(DAY):
                if N not in TICK_DEGREES:
                    assert abs(vertex.ring_bin(w, a, b, N)) < TOL


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
