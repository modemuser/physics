"""One formula for mass, energy, charge and the generations (run 2901).

In the machine's own parts (by_the_clocks.py, run 2941), w on the clock of two, c of three, r of five (the ring), s steady:

    over the day's ticks           E = 15 w^2 + 10 c^2 + 6 r^2 + s^2,    p = 2 sqrt15 w s,
    over the second loop's ticks   N = 8 r^2 + (sqrt5 w + sqrt3 s)^2,    a carrier's m^2 = A^2 6/20 N,

and matter's (mass_in_ticks.py, run 2942), n = N(left half - right half)/16 mirrors from one half to the other,
T = 2 cos(delta + k/3) the generations' step on place k of the wheel, delta the squares on even and on odd ticks
multiplied over E^2,

    m = A |cos(n quarter + (n - 1/2) delta)| ((h_n + T)/4)^2,    h_1 = sqrt2, h_2 = 1;    for n = 2 twice that,

which is a row of brackets of one kind (row_of_brackets.py, run 2953), b(x) = cos^2(x/2) a turn x there and back, theta = delta +
k/3 of a turn, sigma half the mirrors, an eighth of a turn for one and a sixth for two,

    m = A n sqrt(b(n half turns + (2n - 1) delta)) b(theta + sigma) b(theta - sigma);

in one line, polynomials inside polynomials but for the one cosine of delta (nested_polynomial.py, run 2947),

    m^2 = A^2/128 (1 + cos(n half turns + (2n - 1) delta)) (1 + sqrt2^n cos(delta + k/3 of a turn))^4.

In an observer's words, for every vector v of E8's lattice, a root or a body fused from several,

    E = 6 |v|^2 - 6 Y^2 + 18 T3^2 + 4 b_3,    p = -12 Y T3,    m^2 = E^2 - p^2,

|v|^2 the number of roots' worth of length, b_3 colour (ONE-636 is the case |v|^2 = 2). A charged fermion's body is its
own left and right halves, equal in charge and colour, fused (own_halves.py, run 2943). The body that is counted is that
one, and for a down quark, which is never seen alone, the least colourless whole that counts its three generations alike,
the proton (quark_and_its_gluon.py, run 2963); so electron and down quark have one delta, 2/9. The phase of its generation
wheel is the counted body's mass over its energy, and the three masses are the wheel's (ONE-629):

    delta = m^2 / (4 E^2) = 1 / (4 cosh^2 phi),
    m^2 = A^2 (sum over the eight still turns S, and two that commute as one, of n_S(x)^2 + n_T(x)^2),
    n_S(x) = |C M C x| on matter, onto the opposite hand; the quarter turns S makes on a carrier,
    M = (S there + S back)/2, e^(+-i t) for every quarter turn, t = delta/2 for a mirror with a weak part, else delta,
    n_T(x) = the quarter turns one whole turn by the charge leaves over, on a carrier,
    4 C = (S^1/2 + S^-1/2) + (e^(i delta) P + e^(-i delta) P^-1),

S is what the twenty mirrors that spare photon and gluons make and the generation step P leaves still: two of them,
and six sums of three, k = (k_1 + k_2 + k_3)/sqrt3, each a mirror again (still_turns.py, run 2935). One of the eight
joins a left state to its one right state; the up quarks' is the sum of the three left neutrinos', J on their three
generation modes, so from the eight their masses are b_1^2, b_2^2 and nought, b the wheel's. W and Z have 1 and 8/5 from four,
one of which leads onto the electron and the neutrino and does not count, a mass joining two states of one spin (one_spin.py,
run 2948): W 3, Z 24/5.

A state goes to its other half by the fewest turns, and one mode of the up quarks needs two of the eight (two_in_one_go.py, run
2939; that they commute, and that the generation step's own is not among them, are results since run 2954, fewest_turns.py).
A step to an empty place and the weak turn on the same places do, for either empty place, and take a left up quark to its own
right half on the mode that was nought: J is a cross product with the direction the step leaves still, and has nothing there.
So every charged fermion has a mass. Electron and down quark would need two that do not commute, and gain nothing.

The mirror goes there and back as C does (mirror_both_ways.py, run 2940). A single quarter turn is odd, and only the turn leaves
something of it: sin(delta/2) of every mass above, the ratios inside a kind as they were. Two quarter turns in one go are even
and keep cos(3 delta/2) (flipping_step.py, run 2944); a carrier's quarter turns squared stay whole.

C stands between two swaps, where a body is light, and keeps the hand (keeps_hand.py, run 2945): of the half mirror it
has what stays, h_n = 2 cos(half a quarter)^n, without a turn, and C M C = M C^2, so the root of every mass is linear in
T, Koide's form.

C is half the state's own mirror and one step of the generations, each there and back (half_mirror.py, run 2918). What
is split over N ways and joined again counts 1/N a way (split_and_join.py, run 2946): one half in M, one quarter in C,
which is so the mean of two cosines and leaves what nothing turns as it is; the mean of two cosines is a product, two brackets of
one half a way, and so C is computed on all matter. Half a mirror there and back is sqrt2 on
what the mirror moves, so on all charged matter with one mirror 2 sqrt2 C = 1 + sqrt2 (cos(delta) K/2 - sin(delta)
(sqrt3/2) J). On the W and the Z it is not one number and would break m_W = m_Z cos(theta_W): C stands on matter only.

u = p/E = tanh phi the modem's Mercator. Everything that acts is a mirror or a turn (runs 2912, 2913). P, the generation
cycle, is two mirrors in roots without charge; K = P + P^-1 and J = (P - P^-1)/(i sqrt3) are 2, -1, -1 and 0, 1, -1 on
its modes. The mirrors are all of E8's that spare the photon and the gluons, twenty of 120
(all_mirrors.py, run 2915). Four of them, the Higgs's, join a charged state to its own other half: one takes every left
lepton and down quark to its own right half, three, one a generation, take each left up quark to two right ones
(higgs_mirror.py); only the three's sum is still. On matter the part of C S C x on the state's own other half counts; on the leptons and the down
quarks that is sqrt(m) = A' (1 + sqrt2 cos(delta + 2 pi k/3)). A carrier has no halves, no C, and m^2 is its quarter
turns squared: nought on the photon and the gluons; 1 on the W and 8/5 on the Z for each of the four turns made of
mirrors in roots with hypercharge. T, one whole turn by the charge, commutes with all twenty mirrors and brings every whole charge back;
the carriers X of charge 4/3, which no mirror moves, it leaves a third of a turn on, 16/9. The W allows no other angle
(charge_turn.py, run 2916). So nothing is massless but the photon and eight gluons. T takes no state to its other half
and changes no mass of matter. The charges give delta; A is not given. delta is a turn in radians because it is made at
E9: a step of the generations shifts a state along the coil, and in sixty ticks the shifts close and leave the turn
alpha omega = delta, the step back -delta (shift_order.py, run 2919).

Where a mass lands is one rule for charged and neutral, the textbook's: C S C x counts on the opposite hand, among the
three generations, their opposites and the steps between them (fewer_put_ins.py, run 2920). For an electron or
a quark that is its own other half, and the left and the right half have one mass; for a neutrino its antineutrino and
the two steps, its partners (neutrino_mirror.py, run 2914). The twenty close to so(5) + so(5), the eight to so(4) and two
turns that commute with all, the generation step's own and the up quarks' join.

No mirror is named: in E8 with whole numbers a direction is a turn or a stretch, the turns are the 120 mirrors', and those
that commute with the charge and the gluons are the twenty (only_turns.py, run 2921). T is colour's own centre, the order
of two colour turns; it has an i and is none of the 120.

Nor is the photon named (two_loops.py, run 2922). The day's loop of thirty ticks, weak x colour x ring, leaves the
hypercharge still. Of the eight directions between weak and hypercharge that a loop leaves still alone, one more keeps
colour's turn of three: Q = T3 + Y, under a loop of twenty-four, the twenty mirrors' D5 x colour. The two loops share
colour's turn and meet after 120 ticks; cos^2(theta_W) = |Y|^2/|Q|^2 = (30/36)/(12/9) = 5/8.

T is not put in either (second_screw.py, run 2923). On E9 the second loop is a screw, as the day is: after the eight
ticks in which only colour has turned it has climbed along Q, its axis stands off the middle of colour's plane, and the
turn S and the turn by the axis, C, leave S C S^-1 C^-1 = T or its reverse.

The second loop is the day with one bracket (one_exchange.py, run 2924): the day is seven mirrors, one weak, two of
colour, four of the ring; the weak one is exchanged for another, h, and colour's turn survives. Of 107 mirrors ten do it,
all with 24 ticks, five with Q still, neutral weak doublets without colour, the Higgs's charges. L = (s_h s_W) H.

The order of the mirrors (mirror_order.py, run 2925): the weak mirror alone commutes with the six others and has no place
in it; the ring's four are a walk round five places, and h leaves colour alone and joins two neighbours of the walk. The
order picks h and drops out: Q, the mirrors and the ticks at which colour turns alone are the same in all eight orders.

Mirrors are brackets around ticks (tick_brackets.py, run 2926). With a(t) the hub's root after t ticks of the day all 120
mirrors of E8 are brackets: the forces have two opposite ends, a(0) - a(k), weak 15 ticks apart, colour 10, ring 6; the
others are filled over one to six ticks, and h = a(0) + a(1) + a(2). Half a day is s_W, so L = s_h H^16. Any mirror beside
any number of the day's ticks, one direction still and colour's turn kept: only the day and this loop.

The ticks (hub_ticks.py, run 2927). g(t) = <v, a(t)> is the tick's value, on a root 0, +-1 or +-2, the package's own bit:
the mirror in a(t) leaves the state, moves it by one a(t), or turns it over. E is the sum of g^2 over the day, p its even
ticks minus its odd ones, and the shares alpha, omega of a body are the two kinds' sums over E: counted, not put in.

The body matrix (body_matrix.py, run 2928). On the states half a day is a quarter turn J between the two ends e of the
weak bracket, and the doublets come back after two days. M = sum g^2 (J^t e)(J^t e)^T = diag(even, odd) has tr M = E,
4 det M = m^2, and delta = det M/(tr M)^2: the area rho = M/tr M makes of the unit square. No way and no order is named.

That this matrix acts on the coil's plane (q, p) is no choice (one_plane.py, run 2929). A state that is back is back with
its shift, (alpha + omega R)(1 + R^2) = 0 for half a day R on the coil, and that leaves only R^2 = -1; one map, up to a
size and a turn, takes J to R, and delta sees neither. A tick is the mirrors and a step along the coil.

The shift itself is E9's bracket (day_of_sixty.py, run 2930): a state at the place z of the coil shifts every still
direction by its own root. Names since that run: thirty ticks are a frame, sixty a day, when every state is back; above,
'day' is still the thirty. Over the sixty its shifts close.
It steps one frame at a time (one_frame.py, run 2931): a tick reaches two at most, and with two it does not come back.

What C cannot see (tetrahedron.py, run 2932): the gluons and the six X commute with all twenty mirrors and with P, and an X
takes an electron to its generation's down quark. So the two have one C but for delta, which the ticks give. A generation's
positron and three down quarks are the corners of a regular tetrahedron, the charges their heights.

Where E, p and m come from (four_polygons.py, run 2960): a state sits on k corners of a two-gon, a triangle and a pentagon,
each of the length k (p - k)/p, and has a steady part n^2/30; the whole number n, six times the hypercharge, says all, the
corners being its rests by 2, 3 and 5. E = 30 (two-gon/2 + triangle/3 + pentagon/5 + n^2/900), p = n on a corner of the two-
gon and nought off it, m^2 = E^2 - p^2. The mirror that makes mass stands on two of the pentagon's five corners and leaves
three generations.

Every quantity in every language, ticks, polygons and charges, is in one_dictionary.py (run 2961). Read there: p is weak
charge times hypercharge, so a right half has none; delta = (1 - v^2)/4 with v = p/E; and a body is the least state of its
number and roots of the day's own beside it: electron a swap of generations, up quark a gluon, down quark both.

Beside the equation stands one rule, a boost along the generations' wheel (boost_of_the_wheel.py, run 2964): E8 has one
direction that no step, turn, gluon or W sees; a turn along it changes no mass, a stretch takes the lightest up and the
middle one down by one factor. Its size, the quark's share of the proton's charge, is put in there.

Put in, two (runs 2958 and 2959): nothing is told apart that the machine does not tell apart, no place, mirror, way, sense
or tick and neither of a body's halves; and the least is moved, by the square of the distance in E9's own form. The first
says what must read alike, the second takes the nearest that does (nearest_point.py). So a tick is its nine nearest mirrors
once each; a turn is shared evenly between the halves and is the nearest that reads the same both ways, a bracket
(shared_turns.py); a body's halves are told apart by the day, so a mirror must take one to the other, by the fewest turns
and the one that moves the day least, which leaves the gluons and Q still (two_halves.py, least_moved.py, fewest_turns.py);
the generations' step is as near as the mirror and stands beside it, and no generation being told from another it stays
still under what acts (beside_the_mirror.py); the ticks share a step's side by their size. Light has two halves too, at
distance nought. Loose: LOOSE below. What energy, momentum, mass and the charges are is no put-in but a dictionary
(ticks_and_charges.py).

Each tick stands at its own place on the coil, and the day makes of a body one state of E9, whose size is E
(ticks_on_the_coil.py, run 2955): the four clocks are the frames it reaches. Each tick stands at a right angle to the last
(right_angles.py, run 2954): E is the diagonal squared of the rectangle of even and odd ticks, m/2 its area, delta two
brackets of the diagonal's angle.

Delta (pairs_of_ticks.py, run 2949): the ticks one by one give E, two by two m^2/4, both in x^2 - E x + m^2/4, and delta is the
second over E^2. No order of the ticks, no gathering; the path round the coil (day_of_sixty.py) is not used any more.

That mirror (half_loop.py, run 2936): of the five alike one leaves the generations' step still, the electron's own,
on the ring's two places without a generation. Half this loop, twelve ticks, takes every left up quark to its own right half,
the still mode too. How a turn counts that comes once in a loop is not said, so it is no term here.

Between two swaps a body is light (flight.py, run 2937). On E9 one mirror takes a left electron or down quark to its own right
half n frames on, for every n; no frame is told from another, so every wait counts alike, and the sum over all of them
is Dirac's walk. The turn a step, mu, stays the scale A: the stack prefers no wait.

Three generations (three_places.py, run 2938): matter stands on a ring of five places and on their pairs, and if no place in use
is told from another its anomalies add up to nought on three places only. The three had been read off nature.

First and second count (whole_body.py, run 2933). The ticks added up are the charges: -6 Y over the day, -30 T3 even less odd,
-12 Q over the second loop; squared they are how far the day moves the body (hub_ticks.py). Up, up, down in three colours, both
halves of each, are minus the electron's body: E, p and delta = 2/9 are the whole proton's, not its quarks'.

The fourth charge (four_clocks.py, run 2934). The day's ticks added up one by one, by twos, threes and fives read Y, T3, colour
and the generation's place, all of E8. Blind to colour and weak, alike for the generations and nought on the own mirror of
electron and down quark is one charge on matter: lepton number, but for -1 on the right up quark, whose join is a neutrino.
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics import config
from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ("nothing is told from another that the machine does not tell apart: no place in use, no mirror, no way, "
                           "no sense of a turn, no tick, neither of a body's two halves",
                           "the least is moved, by the square of the distance in E9's own form")
# what the equation leans on and the two do not settle (beside_the_mirror.py, nearest_point.py)
LOOSE: tuple[str, ...] = ("the four ways count alike, not the three neighbours",
                          "round the three generations the step comes back to 1 and not to -1",
                          "a side of the step is taken tick by tick first and as one for all ticks second")
LEDGER = ("nothing_told_apart", "least_moved", "stay_and_step_alike", "three_steps_plus", "ticks_gathered")   # both, in the ledger
BORROWED_LAWS: tuple[str, ...] = ("law_mass_joins_hands", "law_mass_joins_one_spin", "law_anomalies_cancel", "law_colourless_whole")
SECTORS = ("leptons", "down", "up")


@mass_cache()
def _simple_charges() -> tuple[tuple[Fraction, Fraction], ...]:
    """(Y, T3) of the simple roots; both are linear, so this fixes them on the lattice"""
    from physics.modem import kind as P
    return tuple((Fraction(P.particle(v).Y), Fraction(P.particle(v).T3)) for v in probes()[:8])      # number: the rank


def probes() -> list[tuple[int, ...]]:
    """the simple roots and their sums of two: enough to fix a quadratic form in eight dimensions"""
    from physics.math import counts
    n = counts.RANK
    unit = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    return unit + [tuple(a + b for a, b in zip(unit[i], unit[j])) for i in range(n) for j in range(i + 1, n)]


def charges(v) -> tuple[Fraction, Fraction, Fraction, int]:
    """(Y, T3, b_3, |v|^2) of any vector of the lattice"""
    from physics.math import e8
    from physics.modem.modulation import lepton_power as LP
    c = _simple_charges()
    Y, T3 = (sum((x * q[i] for x, q in zip(v, c)), Fraction(0)) for i in (0, 1))
    return Y, T3, LP.colour_brightness(tuple(v)), e8.inner(e8.Root(tuple(v)), e8.Root(tuple(v)))


def _sides(v) -> tuple[int, int]:
    from physics.modem.screen import reflect
    ev, od = reflect.sides(tuple(v))
    return int(ev), int(od)


def energy(v) -> int:
    return sum(_sides(v))


def momentum(v) -> int:
    ev, od = _sides(v)
    return ev - od


def energy_from_charges(v) -> Fraction:
    Y, T3, b3, n = charges(v)
    return 6 * n - 6 * Y ** 2 + 18 * T3 ** 2 + 4 * b3                                  # number: ONE-252, 9 b_2


def momentum_from_charges(v) -> Fraction:
    Y, T3, _, _ = charges(v)
    return -12 * Y * T3


def generation_values(name: str) -> set[tuple[int, int]]:
    """(E, m^2) of a name's roots, all generations and colours"""
    from physics.observer.particles import lifted_wheel as LW
    return {(energy(r), energy(r) ** 2 - momentum(r) ** 2) for g in LW.generation_roots(name) for r in g}


@mass_cache()
def bodies(sector: str) -> frozenset:
    """(Y, T3, b_3, |v|^2, E, p) from the charges, of every particle's own two halves, fused (own_halves.py, run 2943)"""
    from physics.observer.particles import own_halves as OH
    return frozenset((*charges(s), energy_from_charges(s), momentum_from_charges(s)) for s in OH.fused(sector))


def energy_momentum(sector: str) -> tuple[Fraction, Fraction]:
    """(E, |p|) of the sector's body, one value"""
    ((E, p),) = {(b[4], abs(b[5])) for b in bodies(sector)}
    return E, p


def body_phase(sector: str) -> Fraction:
    """of the particle's own body"""
    E, p = energy_momentum(sector)
    return (E * E - p * p) / (4 * E * E)


@mass_cache()
def counted(sector: str) -> tuple[int, int]:
    """(E, |p|) of the body the day counts: a particle's own, and for a down quark the proton it is in (run 2963)
    (ansatz: down_quark_in_its_proton)"""
    if config.get("down_quark_in_its_proton") == "itself":
        E, p = energy_momentum(sector)
        return int(E), int(p)
    from physics.observer.particles import quark_and_its_gluon as QG
    ((E, p),) = {(energy(v), abs(momentum(v))) for v in QG.counted_bodies(sector)}
    return E, p


def phase(sector: str) -> Fraction:
    """the turn of one step of the generations, by the counted body
    (ansatz: ticks_gathered)"""
    if config.get("ticks_gathered") == "in their own order":
        from physics.observer.particles import day_of_sixty as DS
        return DS.own_order_angle(sector)
    E, p = counted(sector)
    return Fraction(E * E - p * p, 4 * E * E)


def earlier_phase(sector: str) -> Fraction:
    from physics.observer.particles import quark_phase as QP
    return QP.rule_phases()[sector][1]


def modem_error() -> float:
    out = 0.0
    for s in SECTORS:
        E, p = map(float, energy_momentum(s))
        m, phi = math.sqrt(E * E - p * p), math.atanh(p / E)
        out = max(out, abs(m * math.cosh(phi) - E), abs(m * math.sinh(phi) - p),
                  abs(1 / (4 * math.cosh(phi) ** 2) - float(body_phase(s))))
    return out


def _half_modes(sector: str, half: int = 0):
    """the three modes of a sector's left (0) or right (1) half, one colour"""
    from physics.observer.particles import lifted_wheel as LW
    from physics.observer.particles import mode_apart as M
    return M._modes(next(iter(M._by_colour(LW.SECTORS[sector][half]).values())))


def _whole(xs) -> tuple[int, ...]:
    out = tuple(int(round(float(x))) for x in xs)
    assert all(abs(a - float(b)) < 1e-8 for a, b in zip(out, xs))
    return out


@mass_cache()
def turn(sector: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """(K, J) on the sector's three left modes, from the generation cycle P as a turn of the 248
    (ansatz: nothing_told_apart)"""
    from physics.observer.particles import mode_apart as M
    P, V = M._cycle()[0], _half_modes(sector)
    G = V.conj().T @ P @ V
    p = G.diagonal()
    assert abs(G - (V.conj().T @ V) * p).max() < 1e-8
    return _whole(2 * p.real), _whole(2 * p.imag / math.sqrt(3))


@mass_cache()
def higgs_lands(sector: str, half: int = 0) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """for each of the two Higgses and their reverses that moves this half: the name it lands on, and its strength
    squared on the three modes, one where it is not nought"""
    import numpy as np
    from physics.math import e8
    from physics.modem import kind as P
    from physics.observer import dictionary as D
    from physics.observer.particles import massless as ML
    out = []
    for H in ML._joins():
        Y = H @ _half_modes(sector, half)
        s = np.linalg.norm(Y, axis=0) ** 2
        if s.max() < 1e-8:
            continue
        hit = np.flatnonzero(np.abs(Y).max(axis=1) > 1e-8)
        assert hit.max() < len(e8.ROOTS)
        (name,) = {D.name(P.particle(e8.ROOTS[i])) for i in hit}
        out.append((name, _whole(s / s.max())))
    return tuple(out)


def from_one_half(sector: str, half: int) -> tuple[int, ...]:
    """the strengths squared on one half's three modes, added over what lands on the particle's other half; a join that
    lands on another particle is no mass"""
    from physics.observer.particles import lifted_wheel as LW
    name = LW.SECTORS[sector][1 - half].split("_")[0]
    return tuple(sum(x) for x in zip(*(s for n, s in higgs_lands(sector, half) if n == name)))


def higgs_squared(sector: str) -> tuple[int, ...]:
    """H^2 on the three modes: what both halves have, a mass being one number for the two
    (ansatz: least_moved)"""
    return tuple(min(a, b) for a, b in zip(from_one_half(sector, 0), from_one_half(sector, 1)))


def higgs_on_carriers() -> dict[str, bool]:
    """does a Higgs move it (massless.py, ONE-638)"""
    from physics.observer.particles import massless as ML
    roots, neutral = ML.roots_kept(), ML.neutral_kept()
    return {"gluon": roots["gluon"][0] != roots["gluon"][1] or not (neutral["gluon 3"] and neutral["gluon 8"]),
            "photon": not neutral["photon"], "W": roots["W"][0] == 0, "Z": not neutral["Z"]}


def field_sign(sector: str) -> int:
    """K as an element of E8 (a field) against K as a turn, on the sector's left modes"""
    from physics.observer.particles import colour_shield as CS
    from physics.observer.particles import lifted_wheel as LW
    read = CS.wheel_direction()[LW.SECTORS[sector][0]]
    K = turn(sector)[0]
    assert read in (K, tuple(-x for x in K))
    return 1 if read == K else -1


def bracket(sector: str, field: bool = False) -> list[float]:
    """1 + sqrt2 (cos(delta) K/2 - sin(delta) (sqrt3/2) J) on the three modes
    (ansatz: stay_and_step_alike; ansatz: three_steps_plus)"""
    d = float(phase(sector))
    k = field_sign(sector) if field else 1
    step = -1 if config.get("three_steps_plus") == "to minus one" else 1
    if config.get("stay_and_step_alike") == "the three neighbours alike":
        step *= 2                                                           # the mirror one of three, the two steps two
    return [1 + step * math.sqrt(2) * (k * math.cos(d) * K / 2 - math.sin(d) * math.sqrt(3) / 2 * J) for K, J in zip(*turn(sector))]


def operator_error(sector: str) -> float:
    from physics.observer.particles import extended_koide as EK
    return max(abs(a - b) for a, b in zip(sorted(bracket(sector)), sorted(EK.lam(float(phase(sector))))))


def masses_as_element(sector: str) -> list[float]:
    """the three masses at A = 1 with the Higgs an element of E8 (ONE-646), sorted: the up quarks' first is nought"""
    return sorted(h * b * b for h, b in zip(higgs_squared(sector), bracket(sector)))


def masses(sector: str) -> list[float]:
    """the three masses at A = 1, over the eight still turns and two that commute as one, there and back, sorted"""
    from physics.observer.particles import each_way_half as EH
    return [math.sqrt(x) for x in EH.masses_squared(sector)]


def ratios(sector: str) -> tuple[float, float]:
    from physics.observer.particles import extended_koide as EK
    return EK._ratios(masses(sector))


def miss(sector: str) -> float:
    from physics.observer.particles import extended_koide as EK
    m = EK.measured(sector)
    return max(abs(x / y - 1) for x, y in zip(ratios(sector), EK._ratios(m)))


def hits(sector: str) -> bool:
    from physics.observer.particles import phase_power as PP
    return all(lo <= x <= hi for x, (lo, hi) in zip(ratios(sector), PP.window(sector)))


def report() -> str:
    from physics.observer.particles import phase_power as PP
    out = []
    for s in SECTORS:
        E, p = counted(s)
        w = (f"measured to {miss(s):.1e}" if s == "leptons"
             else ", ".join(f"{lo:.4g}-{hi:.4g}" for lo, hi in PP.window(s)))
        out.append(f"{s}: E {E}, p {p}, delta {phase(s)} = {float(phase(s)):.4f}, "
                   f"ratios {ratios(s)[0]:.5g}, {ratios(s)[1]:.5g} ({w})")
    return "; ".join(out) + f". Put in: {'; '.join(config.get(n) for n in LEDGER)}"


def scales() -> dict[str, tuple[float, float, float]]:
    """sector -> (the body's m over the leptons', the measured A^2 over the leptons', quoted and at one scale)"""
    from physics.observer.particles import quark_angle as QA
    m = {s: math.sqrt(float(4 * body_phase(s))) * float(energy_momentum(s)[0]) for s in SECTORS}
    A = {(s, k): QA.triple(s, k).A ** 2 for s in SECTORS[1:] for k in ("quoted", "common")}
    l2 = QA.triple("leptons").A ** 2
    return {s: (m[s] / m["leptons"], A[s, "quoted"] / l2, A[s, "common"] / l2) for s in SECTORS[1:]}


def scales_hit() -> bool:
    return all(min(a, b) <= x <= max(a, b) for x, a, b in scales().values())


def report_scales() -> str:
    return "; ".join(f"{s} over leptons: the body's m {x:.3f}, measured A^2 {a:.3f} (quoted), {b:.3f} (one scale)"
                     for s, (x, a, b) in scales().items())


def carrier_masses() -> dict[str, float]:
    """the carriers' m at A = 1, their quarter turns under the eight still turns, those that lead onto matter not
    counted (one_spin.py, run 2948), and the turn by the charge"""
    from physics.observer.particles import one_spin as OS
    return {n: math.sqrt(x) for n, x in OS.carriers_squared().items()}


def report_top() -> str:
    return (f"at A = 1 the top {masses('up')[-1]:.3f}, the W {carrier_masses()['W']:.3f}; the top is twice "
            "cos(3 delta/2) C^2, so at most 2")


@mass_cache()
def _heaviest_neutrino_and_electron() -> tuple[float, float]:
    """m at one A: the heaviest neutrino at the angle that makes it lightest, and the electron"""
    from physics.math import alphabet
    from physics.observer.particles import each_way_half as EH
    steps = 60                                                              # number: a grid over the full turn
    angles = [float(alphabet.turn()) * k / steps for k in range(steps)]
    return math.sqrt(min(EH.neutrinos_squared(d)[-1] for d in angles)), masses("leptons")[0]


def neutrinos_lighter_than_the_electron() -> bool:
    nu, e = _heaviest_neutrino_and_electron()
    return nu < e


def report_neutrinos() -> str:
    nu, e = _heaviest_neutrino_and_electron()
    return f"at one A the heaviest neutrino has m at least {nu:.3g} at any angle, the electron {e:.3g}"


def report_carriers() -> str:
    return ", ".join(f"{n} {m:.4g}" for n, m in sorted(carrier_masses().items())) + " in quarter turns"
