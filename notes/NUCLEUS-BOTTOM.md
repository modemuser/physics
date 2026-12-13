# The bottom of the nucleus: what a nucleon is in a holon, and what moves between holons

Laid out 13 Dec 2026, before rebuilding the nucleus from holons. Every piece is marked:
**[Lean]** proven, **[code]** in the package `src/python/physics` with a test, **[record]** computed in a run with a
registry record, **[scratch]** computed in a probe of 8 Dec only (`private/holodeck/nucleus_probes/`, no run, no
record), **[read in]** a measured number used, **[put in]** a choice made by us, **[reading]** an interpretation.
Numbers below were recomputed from the package today unless marked scratch.

## 1. One holon

A holon is one E8: 240 roots, ticking by W (one turn of the nine reflections, order 30), seen by the observer through
the modem (steady part, carriers of period 2, 3, 5) **[code: machine.tick, modem.modulation]**.

What one holon holds: one root, or two roots a, b whose sum is a root (a . b = -1): two E8 in, one E8 out
**[scratch: fuse.py, bracket.py; textbook: E8's bracket [E_a, E_b] = eps(a, b) E_(a+b) iff a . b = -1]**.
The bracket with its signs **[code: particles.feynman.eps]**; Jacobi on every tetrahedron of the raster
**[record: CRY-1888]**. Reused across holons with levels added, [E_a at x, E_b at y] = [E_a, E_b] at x + y, Jacobi holds
**[scratch: two.py]**.

## 2. What a nucleon is

Quark roots u (15), d (30) and their sums. Three quark roots u + u + d add to one root **[scratch: fuse.py, five.py]**,
and that root carries the labels of an antilepton:

| object | root kind (package labels) | (E, O) | day length \|V\|^2 | Q |
|---|---|---|---|---|
| proton root (10) | Lbar, charged | (6, -9) | 15 | +1 |
| neutron root (10) | Lbar, neutral | (-9, 6) | 15 | 0 |
| electron (10) = minus a proton root | L, charged | (-6, 9) | 15 | -1 |
| neutrino (10) = minus a neutron root | L, neutral | (9, -6) | 15 | 0 |
| place (5) = a linked deuteron p + n | e^c | (-3, -3) | 6 | +1 |
| mover (20) = place minus place | ring | (0, 0) | 12 | 0 |
| changer (1), the W root | W | (15, -15) | 30 | -1 |

**[code: light.nucleus.nucleus_objects, particles.all_particles, machine.tick.bits; today]**.
So hydrogen p + e = 0 and a neutron with its neutrino n + nu = 0: closed, they pull on nothing. A proton root and a
neutron root on disjoint slots add to a place: the deuteron is one root, with the labels of a right-handed positron.

The five places h_1..h_5 have product +1 two by two **[code: modem.screen.five_chi]**. A nucleon root has product 1
with three places and 0 with two: those two are its **slot**; ten slots, the ten pairs of places, for each kind
**[code: matter.slots; record CRY-NEW-131]**. Products between nucleon roots, by slot relation **[record: CRY-1898]**:
like kinds +1 sharing a place, 0 disjoint; proton with neutron -1 disjoint (they join: a deuteron), 0 sharing one,
+1 same slot. Three more places make eight (two sets) **[record: CRY-1834]**.

Open at the bottom: whether a holon holds a nucleon as **one root** (the sum) or as **three quark roots**. The holon
runs of 12-13 Dec used one root; 8 Dec built it from quarks.

## 3. The day of a root, and its three parts

The day: thirty bits g_t = <W^t a, theta>, t = 0..29 **[Lean: CRY-1480; code: tick.bits]**. E and O are the sums on
even and odd ticks. Then, on all 240 roots **[record: CRY-1559]**:

    Y = -(E + O)/6,     T3 = (E - O)/30,     Q = -(2E + 3O)/15.

(Which parity carries the 2 depends on where the day is begun. `tick.bits` starts at W^0; `light.nucleus._eo_bits`
starts at W^1, so E and O are swapped there, and the 8 Dec notes write Q = -(3E + 2O)/15. One convention is owed.)

A nucleon's or lepton's day has length 15 and splits exactly into three parts:

    |V|^2 = c^2 + a^2 + R,   c = (2E + 3O)/sqrt(195)  (the charge part),   a = (3E - 2O)/sqrt(195)  (the neutrino part)

| | charge part c^2 = (15/13) Q^2 | neutrino part a^2 | rest R |
|---|---|---|---|
| proton, electron | 15/13 | 432/65 | 36/5 |
| neutron, neutrino | 0 | 39/5 | 36/5 |
| place (deuteron) | 15/13 | 3/65 | 24/5 |

**[code-level numbers, computed today; the split itself scratch: piles.py]**. The neutrino part is along the
neutrino's own (E, O); the rest 36/5 = 7.2 is the place term of 8 Dec.

The same balance of a set, counted on two fives (the tick splits a root's eight numbers into periods 1, 2, 3 and
period 5; counts on three colours a, two weak corners b, five places m) **[scratch: five.py; checked on all 240 roots
and 300 random sets]**:

    D = 10 [sum a^2 - A^2/3] + (15/2)(b_1 - b_2)^2 + (2A - 3B)^2/30 + 6 [sum m^2 - M^2/5].

Between two nucleon roots the bits' pull is X = 3 + 6 (a . b) for like kinds and -6 + 6 (a . b) for unlike
**[scratch: table2.py]**.

## 4. What moves between holons, and how far

Holons sit on a raster with twelve neighbours (face-centred cubic) **[put in]**; the raster's adjacency is two holons
differing by a root **[record: CRY-1888]**.

- **The charge part spreads freely**: the walk's Green function on the raster,
  g(x) from 1 / (1 - lambda), lambda = (cx cy + cy cz + cz cx)/3, g(0) = 1.3446611832 (Watson's number)
  **[read in: Watson's constant, literature; code: matter.nucleus._spread_table, light.kernel; scratch: raster.py]**.
  This is light's job: the push of like charges, long range **[reading]**.
- **The neutrino part (and the rest) is taken in at a share mu of the pixels it passes**:
  K(x) = sum_n (1 - mu)^n P_n(x), from 1 / (1 - mu' lambda); with mu = 1/2 the neighbour weight is
  K(nn)/K(0) = 0.0523 **[scratch: weight.py, piles.py; mu = 1/2 best of a scan against the valley (put in, guided),
  read as the neutrino's bit on 15 of 30 ticks (reading)]**. This is the holding, short range: the neutrino as the
  connector **[reading]**.
- With a deuteron a holon and these two spreads, the valley of stability comes out: best proton number 8, 26, 51, 82 at
  A = 16, 56, 120, 208 (measured 8, 26, 50/52, 82), decay direction right for 2469 of 2702 **[scratch: raster.py,
  weight.py; IAEA table read in for scoring only]**.

## 5. Neutrino and Higgs

The ten neutral lepton-doublet roots (the neutrinos) sit one on each slot. A neutrino on slot P is the Higgs-type root
for the neutrinos on the three slots disjoint from P; the gauge roots cannot tell them apart; one sees either the Higgs
or neutrinos on a slot, not both **[record: CRY-1627]**.

In the nucleus: a neutron may keep its neutrino (n + nu = 0, closed, pulls on nothing) or stand bare inside. With the
best number bare, the deep and the loose last neutrons separate (median 18.1 against 3.3 MeV; all 13 measured unbound
among the loose) **[scratch: the neutrino rule, 8 Dec; IAEA read in for scoring]**.

The Higgs has never entered a nucleus computation.

## 6. Status of the higher pieces built on this

| piece | status |
|---|---|
| bracket, signs, Jacobi | code, record |
| slots, products by slot, layers 1, 3, 6 | code, record (CRY-NEW-131) |
| charge from the day | Lean/record (CRY-1480, CRY-1559) |
| day split c, a, R | numbers recomputed today; split scratch |
| charge spread g | read in (Watson), code in the fitted module |
| neutrino spread K, mu = 1/2 | scratch; mu chosen by a scan |
| valley of stability | scratch |
| neutrino rule (bare or closed neutron) | scratch |
| figures (tetrahedra), worths of helium-4, triton, deuteron, the pairing of two tetrahedra, 1.051 MeV a count | read in (measured), scratch |
| the cluster formula `matter.nucleus` (B(He-4), B(d) measured; PAIR, UNIT fitted) | code, fitted: the fitting route |
| shells by places, links, deuteron rule (runs 2350-2355) | record; order of places put in; the rule selected 3 of 30 |

## 7. Where the bottom breaks (known)

1. **The joined deuteron gains 24 counts inside one holon; measured 1.65** (one nucleon a holon's unit) **or 2.1**
   (two). The fold binds far too much inside, and is invisible between holons (CRY-NEW-134, CRY-NEW-137, CRY-NEW-138).
2. **The gain sits in the wrong place**: one holon holds 12 of the 15 a nucleon can gain (80 per cent); measured, helium-4
   has 45 per cent of a deep nucleon's binding. Binding is mostly between neighbours in nature, mostly inside in ours.
3. **Like neighbours push and every pair is paid the same**: no reward for a closing figure; helium-4's jump
   (1 : 3.8 : 3.5 : 12.7 for d, t, He-3, He-4) is in no count.
4. **One nucleon or one deuteron a holon**: the valley wants a deuteron a holon; the piles used one nucleon a holon.
5. **A nucleon is one antilepton-labelled root, or three quarks**: not settled.
6. **Shells come only from an order of places put in** (CRY-NEW-139); the swap alone has none.
7. **The Higgs is absent**; the neutrino enters only as the part of the day that is taken in, and as the closing partner
   of a neutron.
8. **Two day conventions in the code** (`tick.bits` from W^0, `_eo_bits` from W^1).
9. **Scratch is not code**: the split, both spreads, the valley and the neutrino rule live in probes only.

## 8. Order of building, from here

1. Put the day split (c, a, R) and the two spreads (g free; K taken in) into the package as code with tests; one day
   convention. Nothing fitted.
2. Settle what a holon holds (one root, a deuteron, or quarks) by what the bracket allows, and say it once.
3. Rebuild the four lightest (d, t, He-3, He-4) from these pieces alone, and see where the numbers stand against
   1 : 3.8 : 3.5 : 12.7 before adding anything.
4. Then the neutrino's and the Higgs's roles, one at a time, each asked of the framework.

## 9. Done on 13 Dec (steps 1 to 4)

1. **Code** (`matter.day_split`, `test_day_split`): one day convention (tick.bits from W^0); Q = -(2E + 3O)/15 on all
   240 roots; the three parts of a day; the free spread g with g(0) = 9 Gamma(1/3)^6 / (2^(14/3) pi^4) = 1.34466
   (three times Watson's integral, computed, no longer read in); the taken-in spread K_mu, mu an argument with no
   default. Commit cd144d05.
2. **What a holon holds** (run 2356, CRY-NEW-140): one root. A nucleon root is a nesting of three quark roots (90 ways
   for a proton, 84 for a neutron); the linked deuteron is one root; nothing with three or more nucleons. Breaks 4 and
   5 above are answered: both a nucleon and a deuteron fit; quarks are the nesting inside the nucleon's root.
3. **The four lightest from these pieces alone** (run 2357, CRY-NEW-141): ratios t, He-3, He-4 to d at best 1.25,
   1.25, 2.0 against 3.81, 3.47, 12.72; with deuteron holons allowed they win everywhere (24 inside). Any pair sum caps
   He-4/d at 6. The every-second-holon idea taken out changes no shape. **The missing piece is the cost of motion**:
   the walk has never entered a nucleus.
4. **Neutrino and Higgs** (run 2358, CRY-NEW-142): no neutrino travels between nucleon roots (carriers: 120 ring
   movers, 20 W). The deuteron's join is the Higgs-type relation of CRY-1627, root for root, with the neutron's
   neutrino as the Higgs-type root for the proton's slot.

Next from the bottom: put motion in. A nucleon in a nucleus walks (the walk of the framework, one link a step); its
cost of being confined to a few holons is the term every pair sum lacks.
