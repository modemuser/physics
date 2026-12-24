"""The pairing of a family's two hands: a rule fixed on the leptons, applied unchanged to the quarks (run 2576;
exploring: a match is a guide).

The pair. A Dirac mass joins a doublet's root a (left hand) to a singlet's root b (right hand) of the same charge. The
package's own mass tables (observer.particles.masses.mass_tables) are e|L(-1), u|Q(2/3), d|Q(-1/3), and the day of the standing
corners (masses.standing_day of the neutral L and Lbar, with the amplitudes the lifted tick carries) is the table's
entry. A corner takes a line a to a + h when it meets a standing root h with <a, h> = -1 (modem.screen.feynman), so the
table can join a to b only when b - a is a standing root: the Yukawa vertex as a root sum, a + h = b, <a, b> = 1.

The rule (fixed on the leptons before the quark side was computed):
    which pair   every (a, b) the lifted day's Dirac block joins (a non-zero entry); no family convention enters;
    the angle    the pair fused into one vector (composites' whole rule): u = (E_e - E_o)/(E_e + E_o) of a + b, and
                 Koide's delta = sigma_e sigma_o = (1 - u^2)/4, the product of the fused pair's side shares
                 (not the tick shares alpha omega, which give 6/25 on the leptons: tests/modem/demodulation/test_two_pairs.py);
    amplitude    three laws carried, all r = 1 on the leptons:
                     triangle   r = 1 for every sector (three events of two round the triangle of families);
                     shares     r^2 = sigma_+/(2 sigma_-) with the fused pair's side shares sigma_+- = (1 +- |u|)/2;
                     doppler    r^2 = 2 sigma_-/sigma_+ (run 2812): |c/d|^2 = r^2/2 is the pair's clock
                                (E - |D|)/(E + |D|), the Doppler factor squared at the speed |u| = |D|/E;
    the scale    one relation among three masses on one tick: compared first at one scale (quark_angle's running).
On the leptons the joined pairs are the 30 on different ring places, all at |u| = 1/3: delta = 2/9, r = 1.

The form (quark_angle): sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)); the ratios to the heaviest mass do not
depend on A, so (delta, r) predict two mass ratios a sector.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics.math import counts
from physics.math import alphabet
from physics.modem import kind as P
from physics.cache import disk_cache, freeze, tick_cache
from physics.math.e8 import inner
from physics.observer.particles import composites as C
from physics.observer.particles import masses as Ms
from physics.observer.particles import quark_angle as QA
from physics.observer import dictionary

SECTORS = {"leptons": "e|L", "up": "u|Qu", "down": "d|Qd"}       # sector -> the package's Dirac table
BRANCHES = {"leptons": ("leptons",), "up": ("up", "minus_up"), "down": ("down", "minus_down")}
R_LAWS = ("triangle", "shares", "doppler")
SCALES = ("common", "quoted")
ENTRY_TOL = 10 ** -9                                              # an entry of the day is zero below this


# ------------------------------------------------------------------------------------------------ the pairs

@disk_cache
def _standing() -> frozenset:
    return frozenset(Ms.standing_higgs())


@disk_cache
def _day() -> np.ndarray:
    return freeze(Ms.standing_day(Ms.standing_higgs()))


def table(sector: str) -> tuple[list[P.Particle], list[P.Particle]]:
    """(singlet roots, doublet roots of the sector's charge): the rows and columns of the package's Dirac table"""
    return Ms.mass_tables()[SECTORS[sector]]


def _entries(sector: str) -> dict[tuple, float]:
    rows, cols = table(sector)
    B = Ms.block(_day(), rows, cols)
    return {(a.root, b.root): float(B[i, j]) for i, b in enumerate(rows) for j, a in enumerate(cols)}


def joined_pairs(sector: str) -> frozenset:
    """the (doublet root, singlet root) pairs with a non-zero entry in the lifted day's Dirac block"""
    return frozenset(k for k, v in _entries(sector).items() if abs(v) > ENTRY_TOL)


def vertex_pairs(sector: str) -> frozenset:
    """the pairs whose difference b - a is a standing root: the Yukawa vertex a + h = b"""
    st = _standing()
    return frozenset(k for k in _entries(sector) if tuple(y - x for x, y in zip(*k)) in st)


def entry_sizes(sector: str) -> set[int]:
    """the sizes of the non-zero entries of the Dirac block"""
    return {round(abs(v)) for v in _entries(sector).values() if abs(v) > ENTRY_TOL}


def fused_u(a, b) -> Fraction:
    """|u| of the pair fused into one vector"""
    return abs(C.u_of(C.sides(C.vsum((a, b)))))


def pair_census(sector: str) -> dict[tuple, int]:
    """every pair of the table: (<a, b>, share a ring place, |u| fused, joined by the day) -> count"""
    joined = joined_pairs(sector)
    out = Counter()
    for (a, b) in _entries(sector):
        pa, pb = P.particle(a), P.particle(b)
        out[(inner(a, b), bool(set(pa.places) & set(pb.places)), fused_u(a, b), (a, b) in joined)] += 1
    return dict(out)


# ------------------------------------------------------------------------------------------------ the rule

def rule_u(sector: str) -> frozenset:
    """the |u| the joined pairs carry"""
    return frozenset(fused_u(a, b) for a, b in joined_pairs(sector))


def rule_delta(sector: str) -> frozenset:
    """Koide's delta = sigma_e sigma_o = (1 - u^2)/4 at each side |u| of the joined pairs"""
    return frozenset(QA.side_product(u) for u in rule_u(sector))


def side_shares(u: Fraction) -> tuple[Fraction, Fraction]:
    """(sigma_-, sigma_+) = ((1 - |u|)/2, (1 + |u|)/2): the projection's two shares at |u|, the smaller first. At a
    fused pair's side u (rule_u) they are the side shares sigma_e, sigma_o, not the tick shares alpha, omega."""
    return (1 - abs(u)) / 2, (1 + abs(u)) / 2


def r_squared(u: Fraction, law: str) -> Fraction:
    if law == "triangle":
        return Fraction(1)
    if law == "shares":
        lo, hi = side_shares(u)
        return hi / (2 * lo)
    if law == "doppler":                       # run 2812: |c/d|^2 = r^2/2 = sigma_-/sigma_+ = (E - |D|)/(E + |D|)
        lo, hi = side_shares(u)
        return 2 * lo / hi
    raise ValueError(law)


def rule_r_squared(sector: str, law: str) -> frozenset:
    return frozenset(r_squared(u, law) for u in rule_u(sector))


def form_ratios(delta: float, r: float) -> tuple[float, float]:
    """(m_1/m_3, m_2/m_3), lightest and middle to the heaviest, from Koide's form at (delta, r)"""
    m = sorted(x * x for x in QA.koide_sqrt(1, r, delta))
    return m[0] / m[2], m[1] / m[2]


def prediction(sector: str, law: str, u: Fraction | None = None) -> dict:
    """the rule's delta, r, Q and mass ratios for a sector at one |u| of its joined pairs (the only one if u is None)"""
    if u is None:
        (u,) = rule_u(sector)
    delta, r2 = QA.side_product(u), r_squared(u, law)
    r = math.sqrt(r2)
    return {"u": u, "delta": float(delta), "delta_exact": delta, "r": r, "r_squared": r2, "Q": QA.q_of_r(r),
            "ratios": form_ratios(float(delta), r)}


def measured_ratios(branch: str, scale: str) -> tuple[float, float]:
    m = sorted(QA.triple(branch, scale).masses)
    return m[0] / m[2], m[1] / m[2]


# ------------------------------------------------------------------------------------------------ against the quarks

def scheme_spread(branch: str) -> tuple[float, float]:
    """|quoted - one scale| of (delta, r): how far the scheme moves a triple (zero for the leptons)"""
    if branch == "leptons":
        return 0.0, 0.0
    q, c = QA.triple(branch, "quoted"), QA.triple(branch, "common")
    return abs(q.delta - c.delta), abs(q.r - c.r)


def _cover(centre: float, half: float, lo: float, hi: float) -> float:
    return (min(hi, centre + half) - max(lo, centre - half)) / (hi - lo)


def compare(sector: str, law: str, n_sigma: float = 2) -> dict[tuple[str, str, Fraction], dict]:
    """each branch, scale and |u| of the sector: the rule's (delta, r) against the measured, with the pulls in PDG
    errors, the miss in units of the scheme spread, the mass ratios, and the chance that a fixed delta lands within
    the window max(n_sigma errors, scheme spread) of the measured value (delta uniform on [0, pi/3], a sixth of the turn)"""
    sixth = alphabet.turn() / 6
    out = {}
    for branch in BRANCHES[sector]:
        sd, sr = scheme_spread(branch)
        for scale in QA.scales_of(branch):
            t = QA.triple(branch, scale)
            for u in sorted(rule_u(sector)):
                p = prediction(sector, law, u)
                wd, wr = max(n_sigma * t.delta_err, sd), max(n_sigma * t.r_err, sr)
                out[branch, scale, u] = {
                    "delta": p["delta"], "delta_measured": t.delta, "delta_ratio": p["delta"] / t.delta,
                    "delta_pull": (p["delta"] - t.delta) / t.delta_err,
                    "delta_in_spreads": (p["delta"] - t.delta) / sd if sd else math.inf,
                    "delta_hit": abs(p["delta"] - t.delta) <= wd,
                    "delta_chance": _cover(t.delta, wd, 0, sixth),
                    "r": p["r"], "r_measured": t.r, "r_pull": (p["r"] - t.r) / t.r_err,
                    "r_hit": abs(p["r"] - t.r) <= wr, "r_chance": _cover(t.r, wr, 0, math.sqrt(2)),
                    "ratios": p["ratios"], "ratios_measured": measured_ratios(branch, scale),
                }
    return out


# ------------------------------------------------------------------------------------------------ the rules tried

def _sp(us) -> frozenset:
    return frozenset(QA.side_product(abs(u)) for u in us)


def lepton_rules_tried() -> dict[str, frozenset]:
    """the deltas each rule tried on the leptons gives (runs 2570, 2575 and this run), the day's rule last"""
    (u_L,) = QA.u_by_kind()["L"]
    cen = pair_census("leptons")
    all_le = {k[2] for k in cen}
    shared = {k[2] for k in cen if k[1]}
    mass_term = {k[2] for k in C.pair_u("L", "e^c")}
    (third,) = rule_u("leptons")
    tick = QA.side_product(third)
    return {
        "doublet alone": _sp({u_L}),
        "summed sides (mediant)": _sp({QA.yukawa_pair_u()["leptons"]}),
        "all L + e pairs": _sp(all_le),
        "shared ring place (convention C1)": _sp(shared),
        "mass term L + e^c": _sp(mass_term),
        "a hop": frozenset({tick / QA.HOPS_A_TICK}),
        "the ring of nine": frozenset({tick * QA.HOPS_A_TICK}),
        "joined by the day": rule_delta("leptons"),
    }


def quark_verdict(law: str = "triangle") -> dict[str, dict]:
    """the rule on the quarks under one amplitude law: per sector its |u|, delta, r; at one scale (the rule's scale)
    the ratio delta/measured and the miss in scheme spreads for the all-positive branch; the hits and the number of
    hits chance gives over every branch and scale"""
    out = {}
    for sector in ("up", "down"):
        cmp = compare(sector, law)
        (u,) = rule_u(sector)
        main = cmp[sector, "common", u]
        out[sector] = {
            "u": u, "delta": QA.side_product(u), "r_squared": r_squared(u, law),
            "delta_ratio": main["delta_ratio"], "delta_in_spreads": main["delta_in_spreads"],
            "delta_hits": sum(v["delta_hit"] for v in cmp.values()), "r_hits": sum(v["r_hit"] for v in cmp.values()),
            "entries": len(cmp),
            "delta_chance": sum(v["delta_chance"] for v in cmp.values()),
            "r_chance": sum(v["r_chance"] for v in cmp.values()),
        }
    return out


# ------------------------------------------------------------------------------------------------ after the quarks:
# colour, the gluon, the chronon (computed after the quark side; guides, counted)

def chronon_numerator(sector: str) -> set[tuple[int, int, int]]:
    """(E, D, f) of every joined pair fused, f = -6 (Y_a + Y_b) the pair's hypercharge chronon (walk_spin)"""
    out = set()
    for a, b in joined_pairs(sector):
        E, D = C.energy_momentum(C.sides(C.vsum((a, b))))
        out.add((E, D, P.particle(a).drift + P.particle(b).drift))
    return out


def colour_sum_u(sector: str) -> frozenset:
    """|u| of the joined pairs summed over the three colours on the same ring places (the colourless pair)"""
    groups: dict[tuple, list] = {}
    for a, b in joined_pairs(sector):
        groups.setdefault((P.particle(a).places, P.particle(b).places), []).extend((a, b))
    return frozenset(abs(C.u_of(C.sides(C.vsum(v)))) for v in groups.values())


def with_one_gluon_u(sector: str) -> frozenset:
    """|u| of a joined pair fused with one gluon root (every gluon)"""
    return frozenset(abs(C.u_of(C.sides(C.vsum((a, b, g.root))))) for a, b in joined_pairs(sector)
                     for g in dictionary.of("gluon"))


@disk_cache
def largest_pair_u() -> Fraction:
    """the largest |u| over every sum of two roots: delta = sigma_e sigma_o cannot fall below its value there"""
    from physics.math.e8 import ROOTS
    best = Fraction(0)
    for i, a in enumerate(ROOTS):
        for b in ROOTS[i:]:
            s = C.sides(C.vsum((a, b)))
            if sum(s):
                best = max(best, abs(C.u_of(s)))
    return best


def needed_u(delta: float) -> float:
    """the side |u| at which sigma_e sigma_o = (1 - u^2)/4 equals a measured delta"""
    return math.sqrt(1 - 4 * delta)


def hop_variant(law: str = "triangle") -> dict[tuple[str, str], dict]:
    """delta = sigma_e sigma_o/3 for the quarks only (a colour factor of one hop a colour, not fixed by the structure):
    against each branch at both scales, hit within max(2 errors, scheme spread); delta uniform on a sixth of the turn"""
    sixth = alphabet.turn() / 6
    out = {}
    for sector in ("up", "down"):
        (u,) = rule_u(sector)
        d = float(QA.side_product(u) / QA.HOPS_A_TICK)
        for branch in BRANCHES[sector]:
            sd, _ = scheme_spread(branch)
            for scale in QA.scales_of(branch):
                t = QA.triple(branch, scale)
                w = max(2 * t.delta_err, sd)
                out[branch, scale] = {"delta": d, "measured": t.delta, "in_spreads": (d - t.delta) / sd,
                                      "hit": abs(d - t.delta) <= w, "chance": _cover(t.delta, w, 0, sixth)}
    return out


# ------------------------------------------------------------------------------------------------ run 2813:
# the thirds of the day, and the neutrino that brings a charged lepton's pair to rest

def thirds(v) -> tuple[tuple[int, int], ...]:
    """the squared bits of v over a day, split by the tick's place in the clock of three (t mod 3), each as
    (on even ticks, on odd ticks); the three add to the sides"""
    from physics.modem.demodulation import two_pairs
    g = two_pairs._bits(tuple(v))
    return tuple((sum(x * x for t, x in enumerate(g) if t % 3 == k and t % 2 == 0),
                  sum(x * x for t, x in enumerate(g) if t % 3 == k and t % 2 == 1)) for k in range(3))


@tick_cache()
def neutral_doublet_roots() -> tuple:
    """the roots of the charged leptons' left hand's kind with no electric charge: the doublet's neutral members"""
    from physics.math import e8
    (kind,) = {P.particle(a).kind for a, _ in joined_pairs("leptons")}
    return tuple(r for r in map(tuple, e8.ROOTS) if P.particle(r).kind == kind and P.particle(r).charge == 0)


def neutrino_census() -> dict[tuple[int, int, int], int]:
    """(<a, nu>, <b, nu>, E) -> how many (pair, neutral member) of the charged leptons have it, E the energy of
    a + b + nu; every one has equal sides (asserted): at rest"""
    out: Counter = Counter()
    for a, b in joined_pairs("leptons"):
        for nu in neutral_doublet_roots():
            e, d = C.energy_momentum(C.sides(C.vsum((a, b, nu))))
            assert d == 0
            out[int(inner(a, nu)), int(inner(b, nu)), e] += 1
    return dict(out)


def fourth_link_thirds() -> dict[tuple, list]:
    """pair -> the thirds of a + b + nu for the neutral members with <a, nu> = 0 and <b, nu> = 1 (energy 36)"""
    return {(a, b): [thirds(C.vsum((a, b, nu))) for nu in neutral_doublet_roots()
                     if inner(a, nu) == 0 and inner(b, nu) == 1] for a, b in joined_pairs("leptons")}


# ------------------------------------------------------------------------------------------------ run 2814:
# a pair's squared bits laid on the four links

PAIRING_ORDERS: tuple[tuple[int, ...], ...] = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2))
"""the three orders of period four that lay the even ticks on two links and the odd ticks on the other two, one for
each pairing of the four links: {0, 2}|{1, 3} (the raster's 't mod 4'), {0, 1}|{2, 3}, {0, 3}|{1, 2}"""


def squares_on_links(v, order) -> tuple[int, int, int, int]:
    """the squared bits of v summed on each of the four links over one period of the order (a tuple of links, tick t on
    order[t mod len(order)]; modem.stack.links.ORDERS holds the package's): lcm(day, len(order)) ticks"""
    from physics.modem.demodulation import two_pairs
    g = two_pairs._bits(tuple(v))
    out = [0, 0, 0, 0]
    for t in range(math.lcm(len(g), len(order))):
        out[order[t % len(order)]] += g[t % len(g)] ** 2
    return out[0], out[1], out[2], out[3]


def link_speed_squared(c) -> Fraction:
    """the squared speed of sum_j c_j n_j on four null links with the form 1 - J, time along their sum:
    (4 sum c^2 - S^2)/(3 S^2), S = sum c"""
    s = sum(c)
    return Fraction(4 * sum(x * x for x in c) - s * s, 3 * s * s)


def link_velocity(c) -> tuple[Fraction, ...]:
    """the space part of sum_j c_j n_j as coefficients on the links: c_j - S/4"""
    s = Fraction(sum(c), 4)
    return tuple(Fraction(x) - s for x in c)


# ------------------------------------------------------------------------------------------------ run 2815:
# the ring of five: fifths of the day

def fifths(v) -> tuple[tuple[int, int], ...]:
    """the squared bits of v over a day, split by t mod 5, each as (on even ticks, on odd ticks)"""
    from physics.modem.demodulation import two_pairs
    g = two_pairs._bits(tuple(v))
    return tuple((sum(x * x for t, x in enumerate(g) if t % 5 == k and t % 2 == 0),
                  sum(x * x for t, x in enumerate(g) if t % 5 == k and t % 2 == 1)) for k in range(5))


def place_of_fifth(k: int) -> int:
    """the ring place whose roots carry their bits on the fifth k of the day: (3 - k) mod 5 (read off the charged
    singlets, which carry bits on one fifth only; tests/observer/particles/test_hand_pairing)"""
    return (3 - k) % 5


def turns_a_year(order) -> int:
    """how many times in a year (lcm of the day and the order's period, at least 120 ticks) the links that take the
    even ticks change, counted round the year: the order's own, the same for every root"""
    n = math.lcm(counts.YEAR, len(order))
    pairs = []
    for t in range(0, n, 4):
        block = [order[(t + s) % len(order)] for s in range(4)]
        pairs.append(frozenset((block[0], block[2])))
    return sum(pairs[i] != pairs[i - 1] for i in range(len(pairs)))


# ---- the nucleons on the links (run 2818) -----------------------------------------------------------------------------

from functools import lru_cache as _lru_cache


@_lru_cache(maxsize=None)
def nucleon_sums(label: str) -> dict[tuple, tuple]:
    """the three quark roots of every proton or neutron the dictionary sends (all slots, all quark triples), by what
    they add to as a vector of E8: sum -> the triples (run 2820)"""
    from physics.observer.dictionary import numbers
    from physics.observer.nuclei import seesaws
    out: dict[tuple, list] = {}
    for i, k in enumerate(seesaws.all_slots()):
        for choice in range(len(seesaws.quark_triples(k, label[0]))):
            frames = tuple(tuple(int(x) for x in r) for r in numbers.body_roots(label, i, choice))
            out.setdefault(tuple(sum(x) for x in zip(*frames)), []).append(frames)
    return {total: tuple(triples) for total, triples in out.items()}


def nucleon_landings(label: str) -> dict[tuple, int]:
    """where the three quark roots of every proton or neutron the dictionary sends add to on the four links
    (modem.stack.still_five.links_of): landing -> how many triples (run 2818)"""
    from collections import Counter
    from physics.modem.stack import still_five
    out: Counter = Counter()
    for total, triples in nucleon_sums(label).items():
        out[tuple(int(x) for x in still_five.links_of(total))] += len(triples)
    return dict(out)


def baryon_number_of_frames(frames) -> Fraction:
    """baryon number as a count of frames (run 2820): a third for every frame whose root sits on a colour link,
    signed by the frame's count on the three links read in threes (still_five.threes); frames without colour count
    nothing"""
    from physics.modem.stack import still_five
    return Fraction(sum(still_five.threes(still_five.links_of(r)) for r in frames), 3)


def nucleon_with_a_fourth(label: str) -> dict[tuple, dict]:
    """the nucleon's three quarks with one root more, a root without colour and without electric charge, as a fourth
    frame: for each landing of such a root that leaves a mass (mass^2 > 0 against the links' form), the sum's landing,
    its electric charge and its reading against the day's time (still_five.day_frame)"""
    from physics.math import e8
    from physics.modem import kind
    from physics.modem.stack import still_five
    (base,) = nucleon_landings(label)
    charge = {"proton": 1, "neutron": 0}[label]
    out = {}
    for r in e8.ROOTS:
        r = tuple(int(x) for x in r)
        p = kind.particle(r)
        if p.colour != (0, 0, 0) or p.charge != 0:
            continue
        c = tuple(int(x) for x in still_five.links_of(r))
        total = tuple(a + b for a, b in zip(base, c))
        frame = still_five.day_frame(total)
        if frame["mass squared"] > 0:
            out[c] = {"landing": total, "charge": charge, **frame}
    return out


# ---- which frames may join (run 2821) ---------------------------------------------------------------------------------

@_lru_cache(maxsize=None)
def _nucleon_join_list(label: str) -> tuple:
    """(triple index, kind of the join, hand of the join) for every pair of quark roots of every nucleon whose sum
    is a root (product -1)"""
    from physics.math import e8
    from physics.modem import kind
    out, index = [], 0
    for triples in nucleon_sums(label).values():
        for frames in triples:
            products = sorted(int(e8.inner(frames[i], frames[j])) for i in range(3) for j in range(i))
            assert products == [-1, -1, 0], products
            for i in range(3):
                for j in range(i):
                    if e8.inner(frames[i], frames[j]) == -1:
                        p = kind.particle(tuple(a + b for a, b in zip(frames[i], frames[j])))
                        assert e8.inner(p.root, frames[3 - i - j]) == -1
                        out.append((index, p.kind, p.hand))
            index += 1
    return tuple(out)


def nucleon_joins(label: str) -> dict[tuple, int]:
    """(kind of the join, its hand) -> how many joinable pairs of quarks, over all nucleons of the label"""
    from collections import Counter
    return dict(Counter((k, h) for _, k, h in _nucleon_join_list(label)))


def joins_without_a_hand() -> set:
    """the roots that are a sum of two roots with a hand (product -1) and have no hand themselves"""
    from physics.math import e8
    from physics.modem import kind
    roots = [tuple(int(x) for x in r) for r in e8.ROOTS]
    hand = {r: kind.particle(r).hand for r in roots}
    out = set()
    for a in roots:
        if hand[a]:
            for b in roots:
                if hand[b] and e8.inner(a, b) == -1:
                    s = tuple(x + y for x, y in zip(a, b))
                    if hand[s] == 0:
                        out.add(s)
    return out


def join_allowed(a, b) -> bool:
    """whether two frames may join into one (run 2822): their sum is a root (product -1, E8's bracket keeps the
    vector); the half turn (the hands of the two and of the join are not one or three in number); and, under config
    `joins_keep` = 'baryon count', the count of frames on colour links is kept: threes(a) + threes(b) = threes(a + b)
    as whole numbers"""
    from physics import config
    from physics.math import e8
    from physics.modem import kind
    from physics.modem.stack import still_five
    a, b = tuple(int(x) for x in a), tuple(int(x) for x in b)
    if e8.inner(a, b) != -1:
        return False
    s = tuple(x + y for x, y in zip(a, b))
    if sum(abs(kind.particle(r).hand) for r in (a, b, s)) % 2:
        return False
    if config.get("joins_keep") == "baryon count":
        t = [still_five.threes(still_five.links_of(r)) for r in (a, b, s)]
        return t[0] + t[1] == t[2]
    return True


def joins_census() -> dict[str, int]:
    """all pairs of roots with product -1, counted by the laws of the brackets"""
    from physics import config
    from physics.math import e8
    from physics.modem import kind
    from physics.modem.stack import still_five
    roots = [tuple(int(x) for x in r) for r in e8.ROOTS]
    hand = {r: abs(kind.particle(r).hand) for r in roots}
    count = {r: still_five.threes(still_five.links_of(r)) for r in roots}
    twelve = {r for r in roots if kind.particle(r).kind == (0, 1, 1)}
    out = {"pairs": 0, "half turn": 0, "count changed": 0, "count changed, none of the twelve in it": 0, "allowed": 0}
    law = config.get("joins_keep") == "baryon count"
    for i, a in enumerate(roots):
        for b in roots[:i]:
            if e8.inner(a, b) != -1:
                continue
            s = tuple(x + y for x, y in zip(a, b))
            out["pairs"] += 1
            if (hand[a] + hand[b] + hand[s]) % 2:
                continue
            out["half turn"] += 1
            changed = count[a] + count[b] != count[s]
            out["count changed"] += changed
            out["count changed, none of the twelve in it"] += changed and not ({a, b, s} & twelve)
            out["allowed"] += not (law and changed)
    return out


def nucleons_that_can_collapse(label: str) -> int:
    """how many nucleons have a chain of two allowed joins (join_allowed) to one root: two of the quarks into a
    root, that root with the third"""
    n = 0
    for triples in nucleon_sums(label).values():
        for f in triples:
            n += any(join_allowed(f[i], f[j]) and
                     join_allowed(tuple(x + y for x, y in zip(f[i], f[j])), f[3 - i - j])
                     for i in range(3) for j in range(i))
    return n


# ---- the hydrogen atom as frames on the stack (run 2823) ---------------------------------------------------------------

def _hydrogen_parts(electron: str) -> list[tuple]:
    """(the electron's roots, ...) for 'left' (the left-handed root), 'right' (the right-handed one) or 'pair'
    (a charged lepton's left and right roots, joined_pairs)"""
    pairs = sorted(joined_pairs("leptons"))
    if electron == "left":
        return [(a,) for a in sorted({a for a, _ in pairs})]
    if electron == "right":
        return [(b,) for b in sorted({b for _, b in pairs})]
    assert electron == "pair", electron
    return [tuple(p) for p in pairs]


def hydrogen_vectors(electron: str) -> list[tuple]:
    """the proton's three quarks (their sum, nucleon_sums) with the electron's frames, with nothing between: the
    vectors of E8 they add to, over every proton and every electron"""
    return [tuple(sum(x) for x in zip(p, *e)) for p in sorted(nucleon_sums("proton")) for e in _hydrogen_parts(electron)]


def hydrogen_census(electron: str) -> dict[tuple, int]:
    """(products of the proton's sum with the electron's roots, length^2 of the total, its landing on the links, its
    (energy, momentum) by the sides) -> how many"""
    from collections import Counter
    from physics.math import e8
    from physics.modem.stack import still_five
    from physics.observer.particles import composites
    out: Counter = Counter()
    for p in sorted(nucleon_sums("proton")):
        for e in _hydrogen_parts(electron):
            v = tuple(sum(x) for x in zip(p, *e))
            em = tuple(int(x) for x in composites.energy_momentum(composites.sides(v))) if any(v) else (0, 0)
            out[tuple(int(e8.inner(p, r)) for r in e), int(e8.inner(v, v)),
                tuple(int(x) for x in still_five.links_of(v)), em] += 1
    return dict(out)


def atom_with_light(electron: str, frames: int) -> dict:
    """the proton's three quarks with an electron's root or roots ('left', 'right': the neutral atom; 'pair': both
    roots, charge -1) and `frames` lone frames of neutral light (still_five.NEUTRAL_LIGHT) on the links (run 2824):
    the landing, its electric charge and its reading against the day's time (still_five.day_frame)"""
    from physics.modem.stack import still_five
    base = {"left": (0, 0, 0, 0), "right": still_five.NEUTRAL_LIGHT, "pair": (1, 1, 1, 0)}[electron]
    landing = tuple(a + frames * b for a, b in zip(base, still_five.NEUTRAL_LIGHT))
    charge = -Fraction(landing[0] + landing[1] + landing[2], 3) - landing[3]
    return {"landing": landing, "charge": charge, **still_five.day_frame(landing)}


def turning_a_tick(label: str) -> dict[int, int]:
    """the size of what one tick changes in the three quark frames of a nucleon (still_five.change_size, added over
    the three): size -> how many triples (run 2825)"""
    from collections import Counter
    from physics.modem.stack import still_five
    out: Counter = Counter()
    for triples in nucleon_sums(label).values():
        for frames in triples:
            out[int(sum(still_five.change_size(still_five.links_of(q)) for q in frames))] += 1
    return dict(out)


def bodies_at_rest() -> dict[str, list[tuple]]:
    """the colourless bodies of runs 2816 to 2824 that are at rest against the day's time, as vectors of E8 (the sum
    of their frames), every combination (run 2828)"""
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    neg = lambda v: tuple(-x for x in v)
    pairs = sorted(joined_pairs("leptons"))
    left, right = sorted({a for a, _ in pairs}), sorted({b for _, b in pairs})
    neutrinos = sorted(neutral_doublet_roots())
    protons, neutrons = sorted(nucleon_sums("proton")), sorted(nucleon_sums("neutron"))
    return {
        "right-handed charged lepton": right,
        "lepton pair with a neutrino": [add(a, b, n) for a, b in pairs for n in neutrinos],
        "proton with an antineutrino": [add(p, neg(n)) for p in protons for n in neutrinos],
        "deuteron": [add(p, n) for p in protons for n in neutrons],
        "proton with both electron roots": [add(p, a, b) for p in protons for a, b in pairs],
        "neutron with a left-handed positron": [add(n, neg(a)) for n in neutrons for a in left],
    }
