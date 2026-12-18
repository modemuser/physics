# The modem page: notes (16 Dec)

Built by `visuals/modem/build.py` into `site/visuals/modem.html` (hooked into `tools/build_site.sh` after the holodeck).
Data from the package only (physics.machine, physics.modem, physics.observer, physics.math.kind); words from
`paper/site-words.tex` (keys `mp.*`); tested by `tools/test_modem_page.py`.

## What the old page showed (holodeck/scenes/modem of the old repository, data from the retired core package)

1. Counted: one root at a time, its 30 bits as a strip, a canvas of all 240 roots, E/Q counts, the split α + ω = 1,
   an optional ring of five places.
2. Modem: the four-wave coil over thirty ticks (steady part plus carriers 2, 3, 5; drag, "pull straight",
   "opposite"), the carriers as three rings, the u track, the step (1, u) and the half angle λ.
3. Measured, in three tabs: Map (Mercator's flat chart closed into the sphere), Space-time (a cone of E12's four null links,
   182/56/2 frames), Atom (two shells on a 64-site box); under it a Field panel (u = M/2ρ, N, ψ²).

## What the page is now: three layers, scrolled

1. The machine (E8): a console, 240 roots in eight rows of thirty (E8's Coxeter element's rings), each blinking its bit
   g_t = <w^t α, θ> under the tick w; a speed dial; click a root or pick a particle (a multiplet of today's dictionary)
   and its roots light up while their thirty bits fill in tick by tick.
2. The modem (E9): the chosen root's coil (steady part f/30 as axis, carriers 2, 3, 5 wound round it, from
   physics.modem.modulation's pieces); the coil curls into a ring (w^30 = 1: the day closes), the ring sits on the
   sphere at latitude θ (sin θ = u); the projection is drawn from Mercator's flat chart, height φ (tanh φ = u), to the
   sphere (the owner, 18 Dec: from the chart to the sphere, not from the sphere to the chart). Every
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

## 17 Dec: the modem shown whole (the owner: "The modem is complex ... the crown jewel"; the coil alone was "a squiggly line")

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

## 18 Dec: the page is Visuals

The modem page is now the one Visuals page, site/visuals/index.html (tools/build_visuals.py runs this build; Visuals
first in the Tools menu). No frames: the old scenes are rebuilt as panels on the page's one clock and chosen particle,
with no controls of their own (visuals/DROPPED.md says what came and what went):

- layer 1, right after the console: the Coxeter plane (the roots at w^t a drawn in the plane of E8's own Coxeter
  element c, the hand of c on the rim, the rings of 2, 3 and 5 turning at once; the caption says the tick is not c),
  and the coil (the chronon's tick ring as a phase, its climb n_t on the stack from stack.levels, the bits as beads).
  The coil sits here because it is the tick scene's second half: the tick's ring of the chosen chronon;
- the modem, (a) modulation: the coil animation is gone; (b) projection: the day drawn as a wave, longitude 2 pi t/30
  across, the carriers c2 + c3 + c5 about the class's latitude at scale s = 1/12 (the package has no per-tick
  latitude, so s is the drawing's), the chart's height phi = phi_of_u(sin lat) from the package; on the sphere the
  same wave coils round the latitude, the quarter-shifted part lifting it off the sphere;
- spacetime: the walk, the Weyl walk on the body-centred cube (observer.quantum.walk.weyl_step), twelve steps, again;
- layer 4, the stages at E16 (observer.spacetime.higher): one stage beside ours a tick of the one clock, the five
  kinds in turn (4 shared, ours itself; 3, a sheet; 2, a line; 1, a point; 0, none), each time round the next stage of
  each kind (18 Dec: "5 categories that it should flip through ... the same speed as everything on the page, so you
  can use the speed slider"); the table of the seventy by kind is back (1, 16, 36, 16, 1, from the package), each
  stage a chip of eight dots, shared links green, B's own orange, ours alone blue, the current kind and stage marked;
  the old scene's 3D view of our space: our four links a tetrahedron, the shared sheet, line or point, the slice and
  B's body moving out within each tick at the package's speeds (link_kinematics: v = 3/13, sqrt 3/7, 1/5; the slice
  1/3, 1/sqrt 3, 1), turning 0.2 rad a tick; drag turns it too. The time view beside it is gone (18 Dec: "just
  remove it"), and with it the grid of seventy coloured cells, which the table replaces.

- 18 Dec (the owner): the Coxeter plane's digon, triangle and pentagon no longer sit in the middle at made-up radii; their
  corners are roots of the chosen root's ring (the root with c^15, c^10, c^6 of it), turning with c. One colour rule for a
  bit or signed value on the whole page: 0 neutral, positive orange, negative blue, red for +2 and -2 (bitCol).

## 18 Dec: the depth of the screen (the owner: "put it on the visualization underneath the screen as ... the depth of the holographic quasi-crystal")

A panel of its own right under the screen's, `mp-p-depth` (drawDepth), the sandbox page sandbox/layered-screen.html
rebuilt in the page's form; record CRY-NEW-525. Its numbers are tools/layers_3d.py's `data(DEPTH_RADIUS)`, from
physics.modem.screen.layers (imported, not copied): the points within R = 12 (the sandbox draws 16; 12 keeps the added
data near 96 KB), each on the sheet of its depth k = Σ n_j mod 5, the edges (each one chronon's shadow, k → k + 1), the
hidden plane with the four windows P, −φP, φP, −P and every point's hidden part.

- The one clock: each tick the edges of one chronon's shadow are lit, and the tick passes them to the next (w f_j =
  f_(j+1), from layers.tick_on_n). The picture itself is not spun by the tick: a fifth of a turn a tick would fight the drag.
- Drag on the canvas turns the view about the depth's axis and tips it (pointer events: mouse and touch). This is the
  one named exception to "no control inside a panel" (tools/test_visuals.py, DEPTH_DRAG).
- Colours: the four occupied sheets take the four parts' colours (steady, c2, c3, c5), not the links' four, two of which
  are the page's plus and minus; the empty sheet of depth 0 is the neutral grey; the lit edges are the text's colour.
- Left out of the sandbox's controls (the page's panels carry none): the slider "sheets apart", the ring view of the
  depth, the top-view button (drag straight up reaches it), the switches for edges, tiles, hidden plane and single
  depths, the wheel and pinch zoom, and the two animations "tick" (sheets turning one after the other) and "inflate"
  (Σ, depth k → 3k). They stay on the sandbox page.
- It carries no letter in the chain: PANEL_KEYS stays the modem's five parts; the depth is drawn by `_fig` after (d).
