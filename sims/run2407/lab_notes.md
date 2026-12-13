# Run 2407: the window curve, what a window of k ticks shows in the copies' frame (13 Dec 2026)

**Searched first.** CRY-961 (the tick carries an electron's root to a Higgs-shaped root, a quark, a neutrino and back,
keeping none of charge, colour, B - L or copy tick by tick; old labels), CRY-NEW-194 (the two frames: the tick keeps
every name in its own frame; in the copies' frame a hop keeps them), CRY-1875 (an alpha in the frames). The old labels
were retired from the package on 12 Dec; brought back as `physics.particles.copies` (the copies' frame) for this run.
Run 2406 is left free for a batch run.

**Tested and why.** The observer, moving and keeping the same particle, reads in the copies' frame; a collision is a
window of about hbar/E cut inside the day. Follow every root tick by tick over a day (W, the tick) and read its kind in
the copies' frame; for windows of k = 1, 2, 3, 5, 6, 10, 15, 30 ticks: the number of distinct kinds seen, and the share
of ticks whose kind is a quark or gluon, for roots that start as leptons and roots that start as quarks.

**Predicted (before the numbers).**
- K1: in the copies' frame no matter root keeps its kind over a day (CRY-961 for the electron, extended to all).
- K2: the distinct kinds seen grow with k and saturate at the day (k = 30).
- K3: a lepton's root spends part of its day as quarks (CRY-961: an electron passes through a quark).
- K4: at k = 1 one kind is seen; the share of the starting kind falls with k.

**Results** (out.txt; tests `physics/tests/test_dictionary.py::test_the_window_curve_in_the_copies_frame`).
- K1 holds: in the copies' frame none of the 128 matter roots keeps its kind over a day (CRY-961 for all).
- K2 holds: distinct kinds seen in a window grow with k, about 7.5 to 8.6 at the day.
- K3 holds: an electron's root is a quark or gluon a third of its day (0.333), a u's 0.46, a d's 0.51.
- K4, second half, failed as posed: shares averaged over every start in the day are the day's mean whatever k is
  (forced, not physics). The informative curve is the spread of a window about the day:
  mean |Q_window - Q_day| = 0.374, 0.205, 0.118, 0.032, 0.051, 0.016, 0, 0 at k = 1, 2, 3, 5, 6, 10, 15, 30.
- The labels ride only on the rings of 3 and 5: the charge over a day has Fourier parts only at multiples of 6 and
  10 cycles a day, none of period 2; a window of 15 ticks (half a day) already reads the day exactly; k = 5 nearly
  (the ring of 5 averaged out), k = 6 worse than 5 (the ring of 3 not averaged).
- The day mean is not the particle: for all 240 roots the day means lie on one line, Q = (8/5) Y, T3 = (3/5) Y,
  the direction of the day's reading <alpha, b> (CRY-961: the only thing the tick keeps). An electron's root has a day
  charge of -2/5 .. +4/5 depending on the root, not -1. So the observer's particle is not a day average in the copies'
  frame; it is the copies' label at a tick (the now), which hops keep (CRY-254).

**Reading (not shown).** A short window sees the rings: below 3 ticks the ring of three (colour's clock in the tick's
frame) is not averaged, below 5 the ring of five; a collision of window ~ hbar/E shorter than half a day sees the
carriers, longer sees the day's reading only. Which energy a tick is, is not set here.

**Slips.** None in the numbers; the share measure was a poor choice (above).
**Limits.** Single roots, not bound states; no energy scale for the tick.

## The now: three ticks, sliding (t-1, t, t+1; CRY-NEW-95's default window)

**Asked.** In the now, do we see the actual particle in the majority? **Predicted** (said in chat before the numbers):
yes, the particle should win the now. **Found: no**, for a single root in the copies' frame: of 3840 nows (128 matter
roots x 30), only 968 (0.252) have any kind at least twice; the centre tick is that kind in 600 of them; a root's own
starting kind is its most frequent majority in 4 of 128 roots. In the copies' frame a single root changes kind almost
every tick. In the tick's own frame the now shows the same name always (CRY-NEW-194), trivially.

**So** neither frame alone gives an identity kept both in time and in space: the tick's frame keeps it in time, the
copies' frame in space. Open: whether a bound state (a nucleon as three roots, the seesaw pairs, a deuteron) has a
kind that wins the now; or whether the observer's frame lies between the two (they are conjugate, CRY-981).

## The now as the hour (a third of a day, 10 ticks)

**Asked.** Maybe the now is the hour, between a tick and a day. **Found** (sliding windows, plurality kind, copies'
frame, 128 matter roots x 30): the top kind's share of the window is 0.43, 0.35, 0.28, 0.26, 0.24 at k = 3, 5, 10,
15, 30, and it is the root's own kind 0.10, 0.10, 0.07, 0.06, 0.06. No window shows a single root's particle; the hour
is no better than three ticks. **So** a lone root is not what the observer sees as a particle: the tick's frame keeps
identity in time, the copies' frame in space, no single root both. **Next:** the hour as the now on bound states (a
nucleon as three quark roots, the seesaw pairs, a deuteron): do their combined labels win the hour though their parts
do not. Data comparison (R-ratio, parton momentum fractions) waits until this is understood.

## The windows of resolution: body, frame, hour, tick (code: physics.modem.windows)

**Asked.** High energy as a shrinking window, in the natural units: four frames, one frame, a third of a frame, one
tick. **Thought before the numbers.** The labels ride on the rings of 3 and 5 only, so a window that is a multiple of
15 averages both away (the day shows only the day line), the hour (10) averages the ring of five and keeps exactly the
ring of three, one tick shows everything. **Predicted:** colour vanishes over a day and survives the hour (the shape of
confinement). **Found:** charge as thought (spread about the day 0.370 at a tick, 0.016 at the hour, 0 at the day);
colour did NOT vanish over a day: in the copies' frame colour (p_1, p_3) has a steady part, nonzero in 0.88 of day
windows (largest 0.4), 0.91 at the hour, 0.70 at a tick. Prediction failed for single roots in this frame. **Limits:**
copies' colour is not the tick's frame's colour (the clock of three); single roots are not hadrons. **Next:** a
nucleon's three quark roots through each rung; colour in the tick's frame at the hour.

## The nucleon through the ladder, colour in the tick's frame

**Asked.** The ladder as energy windows in steps (four frames, one frame, the hour, one tick); hadrons a layer with
the property of colourlessness; drill deeper and see colour. **Predicted:** in the tick's frame a single quark's colour
turns with the clock of three, so it averages to zero over a day (a multiple of 3) and not over the hour (10, not a
multiple of 3); the nucleon is colourless at every tick. **Found** (test
`test_colour_shows_below_the_day_and_never_in_a_nucleon`): a single quark shows colour in every window at a tick and
at the hour (1.000), in none at a day and a body (0.000); all 90 quark triples (2/3, 2/3, -1/3) summing to the proton
root are colourless at every tick, so at every rung. Prediction held. The layer boundary is between the hour and the
day, where 3 starts to divide the window.

**The rungs on an energy axis (a guide, one scale put in).** With a day's window at the nucleon's rest energy (the
walk's scale kappa = m_N c^2/30 already in the code) and E proportional to one over the window, E_k = m_N c^2 30/k:
body 0.23 GeV, day 0.94 GeV, hour 2.8 GeV, tick 28 GeV. Measured landmarks, from memory and not compared as data:
Lambda_QCD about 0.2 to 0.3 GeV; the nucleon; colour counting in R and quarks in deep inelastic scattering from about
2 to 3 GeV; gluon jets first seen near 27 to 30 GeV. Below a tick there is no finer window.

## Below a tick, and bigger colliders (a reading, to be tested)

No window is shorter than a tick (`windows.window_shows(0)` raises). On the nucleon's scale the tick sits at
E = m_N c^2 x 30 = 28 GeV; on the hinge's scale (E_h about 185 GeV taken as the tick) the hour is 18.5 GeV, the day
6.2 GeV, the body 1.5 GeV. Either way colliders running at TeV reach the tick already. Reading: above the tick more
energy opens no finer window; it goes into the observer's depth (rapidity: more and harder jets of the same kinds), and
no layer below quarks and leptons appears at any collider. Neck out: quarks and leptons show no substructure at any
energy. The weak scale (W, Z, Higgs, top) lies at or above the tick on the nucleon's scale: where it sits among the
windows (the ring of two, which the labels do not carry) is open, and decides between the two scales.

## Withdrawn: the weak scale as a tension (13 Dec)

I wrote that on the nucleon's scale the weak scale lies above the tick, a tension, and that it decides between the
nucleon and the hinge as the scale. Withdrawn: a window resolves what is inside a body; a heavier body is made at its
own rest energy and read through its own windows, E_k = m c^2 daleth/k with its own m (which `windows.energy_gev`
already takes). Ticks: nucleon 28 GeV, W 2.4 TeV, Higgs 3.8 TeV, top 5.2 TeV (masses recalled). TeV colliders reach the
tick of every known particle. The hinge as a second scale is not needed.

## The three hours are the three colours

gimel = 10 = 1 mod 3, so each hour starts one step further round the ring of three. Found (test
`test_the_three_hours_are_the_three_colours`, `windows.hour_colours`): for all 150 quark roots the day's three hours
show three different colours, each turned round into the next, adding to zero over the day. A day is a red, a green and
a blue hour; colourless over the day as a nucleon is over its three quarks. Not predicted in writing before the check
(thought in chat just before it).
