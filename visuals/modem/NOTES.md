# The modem page: notes (16 Dec)

Built by `visuals/modem/build.py` into `site/visuals/modem.html` (hooked into `tools/build_site.sh` after the holodeck).
Data from the package only (physics.machine, physics.modem, physics.observer, physics.math.kind); words from
`paper/site-words.tex` (keys `mp.*`); tested by `tools/test_modem_page.py`.

## What the old page showed (holodeck/scenes/modem of the old repository, data from the retired core package)

1. Counted: one root at a time, its 30 bits as a strip, a canvas of all 240 roots, E/Q counts, the split α + ω = 1,
   an optional ring of five places.
2. Modem: the four-wave coil over thirty ticks (steady part plus carriers 2, 3, 5; drag, "pull straight",
   "opposite"), the carriers as three rings, the u track, the step (1, u) and the half angle λ.
3. Measured, in three tabs: Map (sphere unrolled to Mercator's chart), Space-time (a cone of E12's four null links,
   182/56/2 frames), Atom (two shells on a 64-site box); under it a Field panel (u = M/2ρ, N, ψ²).

## What the page is now: three layers, scrolled

1. The machine (E8): a console, 240 roots in eight rows of thirty (E8's Coxeter element's rings), each blinking its bit
   g_t = <w^t α, θ> under the tick w; a speed dial; click a root or pick a particle (a multiplet of today's dictionary)
   and its roots light up while their thirty bits fill in tick by tick.
2. The modem (E9): the chosen root's coil (steady part f/30 as axis, carriers 2, 3, 5 wound round it, from
   physics.modem.modulation's pieces); the coil curls into a ring (w^30 = 1: the day closes), the ring sits on the
   sphere at latitude θ (sin θ = u), and the sphere unrolls onto Mercator's chart at height φ (tanh φ = u). Every
   class's line and the reading point (ω = 3/8, u = -1/4, 1/α = 128 at the modem) are drawn on the chart.
3. Spacetime (E12): the four null links n_0..n_3 (Gram 1 - J, signature (3, 1)); the chronon's place over a year,
   T_j(α, c) = (wα, c + g n_j), with the count laid on each link drawn as a point on that link; the other classes'
   chronons faint.

## Added relative to the old page

The tick as one turn of the nine reflections, w^30 = 1; the tick's own 23 rings (lengths 2, 3, 5, 6, 10, 15, 30)
beside E8's Coxeter element's eight rings of thirty (another element of the same order; the console uses the latter as
its layout only, the blinking is the tick's); the seven (E, Q) classes; the periods with zero energy (6, 10, 15, 30,
from physics.modem.modulation.tick_sides.word_carrier); the reading point ω = 3/8; E12's tick on the links with the
default link order (physics.modem.stack.links); particles from today's dictionary.

## Left out, with reasons

- 1/α(0) = 137.06 read down from the modem: needs PDG masses and the screening chain; the page shows only the
  modem's own 128. A later step.
- The 1920 and H0 lead: not a tested number on this page's path; left for the companion's later pieces.
- The atom tab and the field panel (u = M/2ρ, clock and ruler): physics above the modem that is not this page's
  story; their old status lines ("reading / put in") are old-map status and were not carried.
- The step (1, u) and the half angle λ: kept out to keep one picture per layer.

## Old words replaced (old → new)

- Counted / Measured panels → the machine / spacetime layers
- wall, hinge, membrane → the modem
- render → projection
- one link a tick → one link a step (the page says: one link a tick's bit, laid by the modem)
- χ (as a cell) → chronon
- the five χ / tick-frame particle names → the dictionary's multiplets (physics.math.kind)
- old-map ids (none carried); claims linked: CRY-1508, CRY-1588, CRY-1893, CRY-1583, CRY-1057, CRY-1620

## 17 Dec: the modem shown whole (Tom: "The modem is complex ... the crown jewel"; the coil alone was "a squiggly line")

The layer of the modem is now one chain (a nav of five linked blocks, each with a live reading) and five panels on the
one clock and the one root, every number from the package:

- a, modulation: the bits as the steady part plus the carriers 2, 3, 5 (cosines fitted to the exact ring values of
  modulation.tick_sides.word_carrier), the bits' spectrum (lines only at the periods 1, 2, 3, 5), the brightness on each
  part (modulation.brightness_of, adding to 2); the coil stays as a small element under it;
- b, projection: the sphere with every class's latitude and Mercator's chart with every class's height
  (projection.from_counts), the reading point u = -1/4 with 1/alpha = 128 (projection.reading_point, fine_structure);
- c, the stack: frames of E8 drawn in its Coxeter plane (lattice.coxeter_element), the chronon's level over a year
  (stack.levels.level_after), each tick coloured by its link (stack.links), E9's diagram with its marks (math.e8.en,
  math.counts.MARKS: squares add to the year, 120), the root's frame (stack.frame);
- d, the screen: the holographic quasicrystal of the paper's figure, now drawn live from
  modem.screen.quasicrystal.patch (shown holons within R = 9, edges in three golden lengths, the window and its 30
  corners), with the chosen particle's chronons turned by the tick: arrows on the screen, dots in the window
  (quasicrystal.is_shown). The figure left the named-laws page;
- e, demodulation: the height back to the shares, the rings back to the bits, the bits back to the counts.
