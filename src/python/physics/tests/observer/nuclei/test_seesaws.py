"""The tower of seesaws (observer.nuclei.seesaws): each reading is a function, each claim an experiment (runs 2361 to 2366)."""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

from physics.math import e8
from physics.observer.nuclei import seesaws as S
from physics.observer.nuclei.force import day_product as day_force
from physics.observer.nuclei import spin_isospin
from physics.observer.nuclei import slots
from physics.observer import dictionary


def test_the_seesaws_carry_the_package_labels() -> None:
    """the readings agree with the one label set: proton and electron, neutron and neutrino, place and right electron"""
    for k in S.all_slots():
        assert S.names(S.proton(k)) == ("Lbar", 1) and S.names(S.electron(k)) == ("L", -1)
        assert S.names(S.neutron(k)) == ("Lbar", 0) and S.names(S.neutrino(k)) == ("L", 0)
    for k, l in S.deuterons():
        assert S.names(S.place(k, l)) == ("e^c", 1) and S.names(S.right_electron(k, l)) == ("e", -1)
    assert S.names(S.w())[0] == "W"


def test_one_w_trades_every_proton_for_its_neutron() -> None:
    assert all(tuple(p + x for p, x in zip(S.proton(k), S.w())) == S.neutron(k) for k in S.all_slots())
    assert S.loop_sign() == {-1}


def test_the_tower_closes_into_su4() -> None:
    assert len(S.deuterons()) == 30
    for k, l in S.deuterons():
        assert len(S.closure(k, l)) == 12                                   # A3 = SU(4): six seesaws
        simple = (S.proton(k), S.w(), S.proton(l))
        assert [[e8.inner(a, b) for b in simple] for a in simple] == [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
        assert {s.up for s in S.tower(k, l)} | {s.down for s in S.tower(k, l)} == set(S.closure(k, l))
        n_k, p_l = S.partner(k, l)
        assert S.place(k, l) == tuple(a + b for a, b in zip(n_k, p_l))     # the partner deuteron sits on the same place
        assert S.place(k, l) in set(slots.places())


def test_the_day_product_in_slots() -> None:
    nucleons = list(slots.protons()) + list(slots.neutrons())
    assert all(day_force.day_product(a, b) == day_force.day_product_in_slots(a, b) for a, b in itertools.combinations(nucleons, 2))


def test_the_frames_day_product_averages_the_four_renderings() -> None:
    """run 2369 (CRY-NEW-153): the force over a frame is the day product averaged over its four renderings C4^i
    (one a link); the 0-th rendering is the pair itself. For a proton and the neutron on one slot the day product is 0
    and the renderings give 0, 6, 0, 2: the frame's average is 2."""
    k0 = S.all_slots()[0]
    p, n = S.proton(k0), S.neutron(k0)
    per = [day_force.rendering_day_product(p, n, i) for i in range(4)]
    assert per[0] == day_force.day_product(p, n) == 0
    assert per == [0, 6, 0, 2]
    assert day_force.frame_day_product(p, n) == Fraction(sum(per), 4) == 2


def test_channels_and_su4_in_the_mean() -> None:
    for b, (deuteron_channel, singlet) in {0: (54, 6), 1: (42, 18), 2: (30, 30)}.items():
        ch = day_force.channels(b)
        assert ch[(1, 0)] == deuteron_channel and ch[(0, 1)] == singlet
        assert (ch[(1, 0)] + ch[(0, 1)]) / 2 == 30


def test_ground_pulls() -> None:
    assert spin_isospin.ground_pull(2, 1) == (54.0, (0,))
    assert spin_isospin.ground_pull(2, 2)[0] == spin_isospin.ground_pull(2, 0)[0] == 18.0     # like pairs: the singlet sharing a place
    for A, Z in ((3, 1), (3, 2), (4, 2)):
        assert abs(spin_isospin.ground_pull(A, Z)[0] - 30.524174696) < 1e-8


def test_closed_units_barely_pull_on_each_other() -> None:
    """two helium-4 units: the cross pull is the scalar part only, 3/4 w at best per touching pair (run 2397)"""
    best, worst = spin_isospin.cross_pull(4, 2)
    assert abs(best - 0.75) < 1e-12 and abs(worst - 0.375) < 1e-12
    assert best < spin_isospin.ground_pull(4, 2)[0] / 40


def test_one_solve_a_shape_of_the_slots() -> None:
    """Run 2588. A slots are a graph of A edges on the five places; the choices fall into the graphs on five vertices
    with A edges, and one solve a shape gives what the loop over every choice gives, with the isospin mirror
    Z -> A - Z on top (touching_by_choices solves each Z itself)."""
    import math
    counts = [len({spin_isospin.shape(c) for c in itertools.combinations(S.all_slots(), A)}) for A in range(11)]
    assert counts == [1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1], counts
    assert all(counts[A] < math.comb(10, A) for A in range(2, 9))
    for A, Z in ((2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)):
        assert spin_isospin.touching(A, Z) == spin_isospin.touching_by_choices(A, Z), (A, Z)
        assert spin_isospin.ground_pull(A, Z) == spin_isospin.ground_pull_by_choices(A, Z), (A, Z)


def test_the_deuteron_crystal_alternates_in_spin() -> None:
    """k deuterons on touching pixels: ground spin 1, 0, 1 for k = 1, 2, 3, the gains alternate (run 2398, CRY-NEW-186)"""
    c = [spin_isospin.crystal(k) for k in (1, 2, 3)]
    assert [x["spin"] for x in c] == [1.0, 0.0, 1.0] and [x["degeneracy"] for x in c] == [3, 1, 3]
    assert abs(c[1]["pull_per_pair"] - 30.524174696) < 1e-8 and abs(c[2]["pull_per_pair"] - 16.779860852) < 1e-8
    g = [c[0]["total"], c[1]["total"] - c[0]["total"], c[2]["total"] - c[1]["total"]]
    assert g[2] < g[1] and g[2] > g[0]


def test_lithium7_and_the_gap_at_five() -> None:
    """lithium-7 (three deuterons and a neutron) has spin 1/2 and is the mirror of beryllium-7; a fifth nucleon on
    helium-4 gains only 12.4 w, against 91.6 onto the triton and 50.5 onto lithium-6 (run 2398, CRY-NEW-187)"""
    li7, he5 = spin_isospin.touching(7, 3), spin_isospin.touching(5, 2)
    assert li7["spin"] == 0.5 and he5["spin"] == 0.5
    gain = lambda a, b: a["total"] - b["total"]
    assert 12 < gain(he5, spin_isospin.touching(4, 2)) < 13 and gain(li7, spin_isospin.touching(6, 3)) > 4 * gain(he5, spin_isospin.touching(4, 2))


def test_hydrogen_is_a_body_over_four_frames() -> None:
    """Run 2405. One frame shows charges, so a neutral atom arrives as nothing (arrives_as); over four frames
    (over_four_frames) a hydrogen atom that is one root of E8 is a body in 36 of 60 placements, space-like in 18,
    nothing in 6. The electron on a proton's own slot is its opposite root (the pair is zero, not an atom). The
    deuteron is a body in all 30 placements, at rest, (-6, -6, -6, -6), in 12 of them."""
    from collections import Counter
    from physics.math.e8 import inner
    from physics.modem import screen
    sl = S.all_slots()
    assert all(S.electron(k) == S.opposite(S.proton(k)) for k in sl)
    one_root = [(k, l) for k in sl for l in sl if len(k & l) == 1]
    for k, l in one_root:
        v = S.proton(k) + S.electron(l)
        assert inner(v, v) == 2
    forms = Counter(screen.over_four_frames(S.proton(k) + S.electron(l))["form"] for k, l in one_root)
    assert forms == Counter({"body": 36, "space": 18, "nothing": 6})
    # swapping which slot holds the proton reverses the reading (e = -p): the 36 bodies are 18 pairs, each read
    # forward and backward; summed, all 36 cancel. The forward 18 (the deuteron's sign) are three shapes, six each,
    # never on the first link; together a body. The default screen (arrives_as) reads the same four frames.
    for k, l in one_root:
        a = screen.over_four_frames(S.proton(k) + S.electron(l))["links"]
        b = screen.over_four_frames(S.proton(l) + S.electron(k))["links"]
        assert b == tuple(-x for x in a)
    fwd = [x["links"] for x in (screen.over_four_frames(S.proton(k) + S.electron(l)) for k, l in one_root)
           if x["form"] == "body" and sum(x["links"]) < 0]
    assert len(fwd) == 18 and Counter(fwd) == Counter({(0, -2, -4, -2): 6, (0, -1, -2, -3): 6, (0, -3, -2, -1): 6})
    total = tuple(sum(c) for c in zip(*fwd))
    assert total == (0, -36, -48, -36)
    assert all(screen.arrives_as(S.proton(k) + S.electron(l))["form"] ==
               screen.over_four_frames(S.proton(k) + S.electron(l))["form"] for k, l in one_root)
    d = [screen.over_four_frames(S.place(k, l)) for k, l in S.deuterons()]
    assert len(d) == 30 and all(x["form"] == "body" for x in d)
    assert sum(x["at_rest"] for x in d) == 12 and all(x["links"] == (-6, -6, -6, -6) for x in d if x["at_rest"])


def test_the_light_view_and_the_body_view() -> None:
    """Run 2405. E12's two views of E8: the light view (one frame, charges) and the body view (four frames of the turn
    of four) each see four directions; together seven; they share exactly hypercharge; the one direction neither sees
    is 0 on every force carrier and -1, 0, +1 inside each matter multiplet."""
    import sympy as sp
    from physics.math import e8, kind as PA
    from physics.modem import screen
    v = screen.two_views()
    assert (v["rank_light"], v["rank_body"], v["rank_both"]) == (4, 4, 7)
    roots = [tuple(r) for r in e8.ROOTS]
    Y = sp.Matrix([sp.Rational(str(PA.particle(r).Y)) for r in roots])
    assert sp.Matrix.hstack(v["shared"], Y).rank() == 1
    u = v["unseen"]
    g = u / max(abs(x) for x in u if dictionary.name(PA.particle(roots[list(u).index(x)])) != "ring" and x != 0)
    for i, r in enumerate(roots):
        name = dictionary.name(PA.particle(r))
        if name in ("W", "X", "gluon"):
            assert g[i] == 0
        elif name != "ring":
            assert g[i] in (-1, 0, 1)


def main() -> int:
    for t in (test_the_seesaws_carry_the_package_labels, test_one_w_trades_every_proton_for_its_neutron,
              test_the_tower_closes_into_su4, test_the_day_product_in_slots, test_channels_and_su4_in_the_mean,
              test_ground_pulls, test_closed_units_barely_pull_on_each_other, test_one_solve_a_shape_of_the_slots,
              test_the_deuteron_crystal_alternates_in_spin,
              test_lithium7_and_the_gap_at_five):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0



if __name__ == "__main__":
    sys.exit(main())


def test_the_tick_swings_the_neutron_seesaw_onto_the_proton_seesaw() -> None:
    """CRY-1873 (run 2156), per slot and with both seesaws. Under the tick the neutron never rests: each tick it lands on a seesaw root of another slot, a proton
    and a neutron in turn (slot 0: n0 p4 n7 p9 n3 p0 n4 p7 n9 p3), five neutron slots and five proton slots, back after
    ten ticks. Five ticks on, both seesaws stand on the same slot: w^5 neutron(k) = proton(k) and w^5 neutrino(k) =
    electron(k) on all ten slots, and w^5 takes the proton seesaw back to the neutron's."""
    import numpy as np
    from physics.machine import tick
    w = tick.tick_matrix()
    sl = S.all_slots()
    role = {}
    for i, k in enumerate(sl):
        for name, f in (("p", S.proton), ("n", S.neutron), ("e", S.electron), ("nu", S.neutrino)):
            role[tuple(f(k))] = (name, i)
    w5 = np.linalg.matrix_power(w, 5)
    for k in sl:
        n, p, e, nu = (np.array(f(k)) for f in (S.neutron, S.proton, S.electron, S.neutrino))
        assert np.array_equal(w5 @ n, p) and np.array_equal(w5 @ nu, e) and np.array_equal(w5 @ p, n)
        path = [role.get(tuple(int(x) for x in np.linalg.matrix_power(w, s) @ n)) for s in range(10)]
        assert all(path) and [r[0] for r in path] == ["n", "p"] * 5
        assert len({r[1] for r in path[::2]}) == 5 and len({r[1] for r in path[1::2]}) == 5
        assert np.array_equal(np.linalg.matrix_power(w, 10) @ n, n)
    assert [role[tuple(int(x) for x in np.linalg.matrix_power(w, s) @ np.array(S.neutron(sl[0])))] for s in range(10)] == [
        ("n", 0), ("p", 4), ("n", 7), ("p", 9), ("n", 3), ("p", 0), ("n", 4), ("p", 7), ("n", 9), ("p", 3)]


def test_hydrogen_as_its_seesaw_pair_is_hydrogen_on_even_ticks_and_neutron_neutrino_on_odd() -> None:
    """Run 2415. Hydrogen as its seesaw pair, the proton root p(k) and the electron root e(l), k != l: every tick the pair
    changes, (p, e) on even ticks and (n, nu) of other slots on odd ticks, in all 90 placements. Its sum is a root
    exactly when the slots share one index (60), and then a ring root of one wave of period five."""
    import numpy as np
    from physics.math import kind as particles
    from physics.modem.screen import raster as E
    from physics.machine import tick
    w = tick.tick_matrix()
    sl = S.all_slots()
    role = {}
    for k in sl:
        for name, f in (("p", S.proton), ("n", S.neutron), ("e", S.electron), ("nu", S.neutrino)):
            role[tuple(f(k))] = name
    idx = {tuple(r): i for i, r in enumerate(e8.ROOTS)}
    sums = 0
    for k in sl:
        for l in sl:
            if k == l:
                continue
            p, e = np.array(S.proton(k)), np.array(S.electron(l))
            for s in range(30):
                ws = np.linalg.matrix_power(w, s)
                got = (role.get(tuple(int(x) for x in ws @ p)), role.get(tuple(int(x) for x in ws @ e)))
                assert got == (("p", "e") if s % 2 == 0 else ("n", "nu"))
            v = tuple(int(x) for x in p + e)
            assert (v in idx) == (len(k & l) == 1)
            if v in idx:
                sums += 1
                assert dictionary.name(particles.particle(v)) == "ring" and int(E.PURE[idx[v]]) == 5
    assert sums == 60
