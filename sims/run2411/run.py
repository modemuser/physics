"""Run 2411: the ladder in the game loop, antimatter first (machine.world). Writes out.txt beside it."""
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src" / "python"))
import numpy as np

from physics import e8, labels as L, particles as P
from physics.e8 import Root
from physics.machine import tick, world, loop as Lp
from physics.nuclei import seesaws as S

out = open(Path(__file__).with_name("out.txt"), "w")


def say(*a):
    print(*a)
    print(*a, file=out, flush=True)


W = tick.tick_matrix()
ROOTS = [Root(r) for r in e8.ROOTS]
name = {r: P.particle(r).name for r in ROOTS}
slots = S.all_slots()


def triples(target, charges):
    col = [Root(x.root) for x in P.all_particles() if x.name != "gluon" and L.hour_pair(tuple(x.root)) != (0, 0)]
    by_q = {q: [r for r in col if P.particle(r).charge == q] for q in set(charges)}
    a_s, b_s, c_s = (by_q[q] for q in charges)
    out_ = set()
    for a in a_s:
        for b in b_s:
            for c in c_s:
                if len({a, b, c}) == 3 and a + b + c == Root(target):
                    out_.add(tuple(sorted((a, b, c))))
    return sorted(out_)


k0 = slots[0]
PT = triples(S.proton(k0), (F(2, 3), F(2, 3), F(-1, 3)))
NT = triples(S.neutron(k0), (F(2, 3), F(-1, 3), F(-1, 3)))
say("proton triples", len(PT), Counter(tuple(sorted(name[q] for q in t)) for t in PT))
say("neutron triples", len(NT), Counter(tuple(sorted(name[q] for q in t)) for t in NT))

# ---------------------------------------------------------------- rung 0: the arrow
say("\n== rung 0")
w = world.World()
w.add(PT[0], tag="p"); w.add([S.electron(k0)], tag="e")
start = [c.x for c in w.chronons]
w.step(Lp.YEAR); w.unstep(Lp.YEAR)
say("0a World: a year forward and back returns every chronon:", [c.x for c in w.chronons] == start)
Wr = tick.tick_matrix(tuple(reversed(tick.STANDARD_ORDER)))
say("0a W^-1 is the tick with its reflections in reverse order:", np.array_equal(Wr @ W, np.eye(8, dtype=np.int64)))
same_drift = 0
for a in ROOTS:
    f = world.World(); f.add([-a]); f.step(Lp.DAY)
    b = world.World(); b.add([a]); b.step(Lp.DAY); x_end = b.chronons[0].x; b.unstep(Lp.DAY)
    same_drift += f.chronons[0].x == tuple(-v for v in x_end)
say("0b a day of -a forward moves as a day of a backward, on all 240:", same_drift)
cpt = 0
for a in ROOTS:
    b = world.World(); b.add([a]); b.step(Lp.YEAR)
    x_end, a_end = b.chronons[0].x, b.chronons[0].root
    path_back = []
    for _ in range(Lp.YEAR):
        b.unstep(1); path_back.append(b.chronons[0].x)
    m = world.World(order=tuple(reversed(tick.STANDARD_ORDER)))
    m.add([-Root(int(v) for v in Wr @ np.array(a_end, dtype=np.int64))], at=x_end)
    path_fwd = []
    for _ in range(Lp.YEAR):
        m.step(1); path_fwd.append(m.chronons[0].x)
    cpt += path_fwd == path_back
say("0c a's year backward = -W^-1 a's year forward with the reflections reversed, on all 240:", cpt)

# ---------------------------------------------------------------- rung 1: e+ e-
say("\n== rung 1: a chronon and its opposite, placed to meet at tick 7")
met_at = Counter()
for a in ROOTS:
    d = sum((np.linalg.matrix_power(W, s) @ np.array(a)) for s in range(7)) * 2
    w = world.World(); w.add([a], tag="+"); w.add([-a], at=tuple(int(v) for v in d), tag="-")
    seen_before = (w.seen("+"), w.seen("-"))
    w.step(Lp.DAY)
    met_at[(w.annihilations[0][0] if w.annihilations else None)] += 1
say("first meeting tick over the 240 pairs:", dict(met_at))
pos = S.proton(k0)
say("the positron's root is proton(k):", name[pos], P.particle(pos).charge, "; the electron's", name[-pos], P.particle(-pos).charge)

# ---------------------------------------------------------------- rung 2: p and e never annihilate
say("\n== rung 2")
bad = sum(1 for t in PT for k in slots if any(q == -S.electron(k) for q in t))
say("proton triples x electrons with a quark opposite to the electron:", bad, "of", len(PT) * len(slots))
w = world.World(); w.add(PT[0], tag="p"); w.add([S.electron(k0)], tag="e"); w.step(4 * Lp.YEAR)
say("one proton and one electron on one holon, four years: annihilations", len(w.annihilations))

# ---------------------------------------------------------------- rung 3: p pbar on one holon
say("\n== rung 3: a proton triple and an antiproton triple on one holon")
ann = Counter(); left_names = Counter()
for t1 in PT:
    for t2 in PT:
        w = world.World(); w.add(t1, tag="p"); w.add([-q for q in t2], tag="pbar")
        ann[len(w.annihilations)] += 1
        if len(w.annihilations) < 3:
            qs = [c.root0 for c in w.group("p")]; aqs = [c.root0 for c in w.group("pbar")]
            sums = Counter(("root" if (q + a) in e8.INDEX else "zero" if not any(q + a) else "no") for q in qs for a in aqs)
            left_names[(len(w.annihilations), tuple(sorted(sums.items())))] += 1
say("pairs annihilated (0..3) over 8100 proton-antiproton choices:", dict(sorted(ann.items())))
say("left over: q + qbar' sums (root = a meson as one root):", dict(left_names.most_common(6)))

# ---------------------------------------------------------------- rung 4: does the tick keep a chronon's kind
say("\n== rung 4")
keeps = sum(1 for a in ROOTS if name[Root(int(v) for v in W @ np.array(a))] == name[a])
say("roots whose name the tick keeps:", keeps, "of 240")
quark_to_lepton = 0
for t in PT:
    for q in t:
        r = q
        for _ in range(Lp.DAY):
            r = Root(int(v) for v in W @ np.array(r))
            quark_to_lepton += name[r] in ("L", "Lbar", "e", "e^c")
say("a proton's quarks turned into a lepton in a day, summed over 90 triples x 3 x 30 ticks:", quark_to_lepton)

# ---------------------------------------------------------------- rungs 5 and 6: atoms; p and pbar apart
say("\n== rung 5: bodies over four years (spread of the nucleus, nucleus-electron separation, what the screen shows)")
k_h = next(k for k in slots if len(k & k0) == 1)   # hydrogen: the electron on a slot sharing one index
say("hydrogen's slots", sorted(k0), sorted(k_h), "; p + e is", name[S.proton(k0) + S.electron(k_h)])
qqq_p = [t for t in PT if all(name[q] == "Q" for q in t)]
qqq_n = [t for t in NT if all(name[q] == "Q" for q in t)]
say("Q Q Q triples: proton", len(qqq_p), " neutron", len(qqq_n))
for label, nuc in [("hydrogen", [qqq_p[0]]), ("deuterium", [qqq_p[0]] + ([qqq_n[0]] if qqq_n else [NT[0]])),
                   ("hydrogen, mixed proton", [PT[0]])]:
    w = world.World()
    for t in nuc:
        w.add(t, tag="nucleus")
    w.add([S.electron(k_h)], tag="e")
    rd = []
    for y in range(4):
        w.step(Lp.YEAR)
        rd.append((w.spread("nucleus"), w.separation("nucleus", "e"), w.seen("nucleus"), w.seen("e"), w.seen()))
    say(f"{label:24}", rd)

say("\n== rung 6: a proton and its exact antiproton two edges apart, four years")
met = Counter()
for t in PT[:30]:
    for d in ROOTS[:60]:
        w = world.World(); w.add(t, tag="p"); w.add([-q for q in t], at=tuple(2 * v for v in d), tag="pbar")
        w.step(4 * Lp.YEAR)
        met[len(w.annihilations)] += 1
say("annihilated pairs (30 triples x 60 offsets):", dict(sorted(met.items())))
met = Counter()
for a in ROOTS:
    for d in ROOTS[:60]:
        w = world.World(); w.add([a]); w.add([-a], at=tuple(2 * v for v in d))
        w.step(4 * Lp.YEAR)
        met[len(w.annihilations)] += 1
say("a lepton-like single chronon and its opposite, same offsets (240 x 60): annihilations", dict(sorted(met.items())))
out.close()
