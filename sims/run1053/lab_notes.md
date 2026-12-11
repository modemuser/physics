# Run 1053: the body's three counts on its links (2026-11-18, probe; boxes W42, W45, W46)

The tower's lowest storeys are sizes 1, 3, 6 (a clock; time plus a direction; a pair). The ten numbers of
general relativity's source are "time plus a direction" taken twice: 1 + 3 + 6. For the field these are one
quantity on the links counted plainly, with the link's direction, and with the direction twice (`Links.lean`).
This run does the same for the body.

What is counted. In one step a site takes from each of its eight neighbours what passes the three mirrors
(run 1051), then the mass flip. The amount arriving along the link e is that neighbour's share of the new
weight at the site: the new amplitude paired with the part that came along e. The eight shares add up to the
new weight exactly. For a wave with momentum p the part along e is Q A_e e^{-i p.e} psi.
  count 0: the sum of the shares;  count 1: the sum of e_i x share;  count 2: the sum of e_i e_j x share.
On this lattice e_i e_i = 1 for every link, so the diagonal of count 2 is count 0 and says nothing; for the
diagonal two steps in a row are needed (as for the field: squares of four neighbours). Over two steps the
shares belong to pairs of links (e, e') and the displacement is d = e + e'.

Predictions (v = dE/dp, the speed, from the law cos E = cos(mu) (ccc + sss)).
B0. Count 0 is 1 (the weight), exactly.
B1. Count 1 is the speed v_i, for every mass and every spin state, to 1e-8. (Argument: the sum of e_i x the
    part along e is the slope of the step in p_i, and both spin states have the same law.)
B2. One step, i not j: guess count 2 = v_i v_j in the mean over the two spin states. Not sure for single states.
B3. Two steps: the sum of d_i d_j x share, over 4, is v_i v_j for all six, in the mean over spin. Guess.
B4. If B3 holds: phase per step x (count 0 + the trace of the two-step count / 4) is E (1 + v^2) = E + p.v for
    small values: the amount a body is forced to write in a flat field (paper II). And phase x count 1 is the
    momentum for small values.

Results (`counts1053.py`, `res_counts.json`; 300 random momenta and masses, both spin states).
(The first printed line, "the eight parts add up to the step: 0.89", is a bad check of mine: the parts carry
e^{-i p.e}, which is the wave's phase only on the part of the octonion where "times i from the right" is i.
On that part they add up, as B0 shows.)
B0 held: 1.6e-15, one step and two.
B1 held: count 1 is the speed dE/dp for every state, to 2e-10 (the accuracy of the difference), one step and
   two. The body's share on its links, counted with the link's direction, is exactly how fast it goes.
B2 failed. One step, i not j: count 2 is not v_i v_j. It is 0 for xy and yz and -sin(2 p_y) for xz, the same
   for every mass (-0.389 at p_y = 0.2, -0.060 at 0.03), and it does not vanish for a slow body. It is a part
   of the move (the middle axis), not a stress.
B3 failed. Two steps: the diagonal is 0.91 for a body at rest with mass 0.3, where v_i v_i = 0. It is
   cos^2(mu): the body goes at full speed at every step and turns back with the mass, so "direction twice" on
   its links counts the zigzag, which is always there, and not the mean motion.
B4 failed with B3: E x (1 + trace) = 1.12 at rest against E = 0.30.

What the failure shows (worked out after the run).
- The second count on the body's links is not its stress. A body at rest has no stress, and its zigzag has
  "direction twice" equal to one on every axis at every step.
- The stress of a wave is its speed along i times its momentum along j. The speed is count 1, exact. The
  momentum is the winding of the wave's phase from site to site, which is not on the links as a share: it is
  what paper II calls the remembered direction (the tower: "a held bit on a link").
- So the ten numbers of a body are two fours multiplied: (phase per step, winding along x, y, z) times
  (weight, share with direction x, y, z). Time-time: phase x weight (energy). Time-space: winding x weight
  (momentum), or phase x share with direction (energy flow); for paper I's law these are equal, on the lattice
  not exactly (run 1047: 3% at mass 0.3). Space-space: winding x share with direction (stress).
- What a body is forced to write, E + p.v (paper II), is then phase x weight + winding x share with direction:
  the time-time number plus the trace of the space-space ones. That part of the stress is already written.
  What is not written is the part of winding x share with direction that has no trace (five numbers), and
  the winding x weight (three numbers, the label).
- The 36 numbers that can be read off one octonion at one site (run 1051) hold the weight and directions, but
  not the phase per step and not the winding: those need the neighbour in time and the neighbours in space.

Summary. Predictions B0, B1 held; B2, B3, B4 failed. The body's ten numbers are not three counts of one
quantity on its links, as the field's are. They are (how fast its phase turns in time and from site to site)
times (how much of it is there and which way it is going). Nothing here is in Lean; the last part is by hand.
