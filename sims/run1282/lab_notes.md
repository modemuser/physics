# Run 1282: handed matter on the slab (the tower's runs 600 to 605, redone)

Stage 5 of bringing the tower onto the map. Source, read only: a private notebook,
runs 600 to 605 (lines 3481 to 3486). Map records: MAT-106, MAT-107, MAT-108, MAT-109 (sandbox leads),
MAT-075, BOD-043, BOD-048, BOD-051, BOT-056, BOT-059, WAL-088, WAL-160. Lean beside it: `Mixed/Particles/HandedSlab.lean`.

## Searched first

- `registry.py find Weyl doubler`, `domain wall slab`, `chirality hand`: nothing. `find Wilson`: only MAT-108.
  `find doubling`, `handed`, `mirror hand`, `eight links`: BOT-056, BOT-059, BOD-043 (`body_and_mirror`,
  `weylMirror_re`), BOD-048 (`mirror_flips_hand`, `twist_law`), BOD-051, MAT-075, MAT-106 to MAT-109.
- `seen.py` with the same words: only MAP.md, the MAT-108 record, and one line of notes/lab_notes.md (run 191's
  Wilson term over eight neighbours with c_x c_y c_z). No earlier redo of runs 600 to 604.
- What the map already has that matters most: `TopDown/Dynamics/Body/DiracWalk.lean` says in its header that the
  body's move `weyl p = qx(p0)·qy(p1)·qz(p2)` "is the walk of Bialynicki-Birula 1994 and of D'Ariano and
  Perinotti 2014 on this lattice". So run 600's walk is the map's own body move, not a stranger.
  `MassLaw.weylMirror` is the other of the two inequivalent forms (axes in the other order). Second read, computed: `weyl(p)` is D'Ariano and Perinotti's first form at `−p`, `weylMirror(p)` their second at `−p`; the same walks up to the sign convention of the momentum.

## Tested

(a) The massless points (u = ±1, the walk's two phases meet) of `weyl` over the true zone of the
body-centred net (the cube modulo the shifts by (π,π,0) and its turns), at quasi-energy 0 and π, and
their hands. (b) Run 601's rule ψ(s+1) = (1 − M_eff(s))ψ(s) with M = −m₀ below, +m₀ above: an exact
criterion for a bound mode. (c) Run 602's mismatch share d(k) = (1 − c_x c_y c_z)/2: from which
definition it comes, and whether a count of whole bits gives it. (d) Runs 603, 604 in outline: U₊U₋,
U₊U₊, and run 604's mixer, scanned once. (e) Against the map: whether the map's body doubles; and,
one round, whether the map's line walk with the turn flipped on a stretch (WAL-160's mirrored rule)
holds modes at the stretch's edges, as a slab where the mass changes sign does.

## Predicted before (written before the first real run)

The lead's guesses:
- H1: two Weyl points of opposite hand at quasi-energy 0, and a second pair at π.
- H2: a mode binds when |1 − M_eff| is below one on one side and above one on the other; so the
  physical mode binds for 0 < m₀ < 1, and a doubler with W ≥ 2 never binds when m₀ < 1.
- H3: "the Wilson term by counting" is an identity of the chosen mismatch definition; the machine
  does not yet supply it (603, 604 found no strictly local step with that effect).
- H4: nothing in runs 600 to 604 uses the tower's gates; it is the borrowed Weyl walk with textbook
  domain walls, read in tower words.

Mine, by hand before running:
- P1: H1 holds exactly: at 0 the points k = 0 and (π/2,π/2,π/2); at π the points (π,0,0) and
  (−π/2,−π/2,−π/2). Exact identities: weyl((π/2)³ + δ) = weyl(δ0, −δ1, δ2) and weyl((π,0,0) + δ) = −weyl(δ):
  each point is the particle at k = 0 seen with one axis reversed or not, so the hands are +, −, +, −
  (sum nought at each quasi-energy). On the cube [−π,π]³ the count is 8 at each quasi-energy (the cube
  is four copies of the zone), which is run 600's eight.
- P2: H2's form holds; its numbers do not. For m₀ > 0 the criterion is exactly |W| < m₀ < 2 − W.
  So the physical mode binds for 0 < m₀ < 2 (not only below 1), any W ≥ 1 never binds the one hand at any m₀ > 0,
  and the BCC walk's one doubler under run 602's count has W = 2·(1/2) = 1, the edge case: it binds
  for no m₀ at all. Run 601's W = 2, 4, 6 are the cubic net's doublers, not this walk's.
- P3: d(k) is the mean over the eight neighbours of (1 − cos(k·h))/2, the share in the difference of an
  event of two between a place's amount and its neighbour's, for a plane wave; equal to (1 − csym)/2.
  A count of whole bits (a square wave) agrees with it only at quarter-turn points (0, 1/2, 1 there);
  at a generic k it gives |θ|/π per neighbour instead of sin²(θ/2). So "by counting" is a reading.
- P4: the map's body (DiracWalk.step: w on one hand, its conjugate on the other, flip by a) doubles
  exactly as run 600 (it is the same walk), and the flip gives the doubler exactly the particle's mass:
  the map has no Wilson term.
- P5 (one round, a guess by analogy with a mass that changes sign on a line): the line walk with the
  turn −θ on a stretch and θ off it has eigenstates inside both gaps (near quasi-energy 0 and π),
  held at the two edges of the stretch.
- P6 (603, 604): U₊U₋ and U₊U₊ have more closings than U₊, not fewer; the mixer of 604 at θ = π/8, π/4
  closes the gap on whole surfaces. One round each; whatever comes out is reported, not chased.

## Results

All numbers below are computed by `run.py` (results.json) unless marked proven (in
`Mixed/Particles/HandedSlab.lean`, checked with `lake env lean -DautoImplicit=false`, no errors) or by hand.

**(a) Massless points (H1 held, P1 held).**
- Proven: the walk's two phases meet exactly where all sines are nought and the cosines multiply to ±1, or all
  cosines are nought and the sines multiply to ±1 (`re_eq_one_iff`, `re_eq_neg_one_iff`). On the quarter-turn
  points, modulo the half-turn shifts in two coordinates (`fcc_shift_*`): at quasi-energy 0 exactly the classes of
  0 and (π/2)³; at π exactly the classes of (π,0,0) and (−π/2)³ (`massless_zero`, `massless_pi`, `classes_disjoint`);
  8 points of the cube each (`cube_counts`). Computed on the 48³ grid: the same, 8 cube points each, 2 classes each.
- Proven: near each point the walk is the walk near 0, with the momentum or its reflection (δ0, −δ1, δ2), times ±1
  (`doubler_is_reflected`, `pi_point`, `antidoubler`); the reflection has determinant −1 (`reflection_det`).
  Hands: 0 and (π,0,0) one hand, (π/2)³ and (−π/2)³ the other; one of each at each quasi-energy. Computed:
  sign det of the Jacobian of h (w = ±(1 − h·e)): +1, −1 at 0; +1, −1 at π.
- Proven: the doubler's law is the map's mirror body's law, ccc − sss (`doubler_law_is_mirror`); grid check 4e-16. Only the law (half trace): as a walk the doubler is j·(mirror body)†·j⁻¹, the mirror body run backward (second read, computed to 2e-16), and the mirror body at its own rest point has the particle's hand; so BOD-043's mirror is not the hand mirror.
- Proven: the map's body with its flip (`DiracWalk.step`) has at the doubler exactly its law at rest, U + U⁻¹ = 2cos a
  (`doubler_point_law`, `doubler_same_mass`). In the map's two-step law (`dirac3_dispersion`, with r only as r²) the pair at quasi-energy π has the law at rest too: four classes, not two (second read, by hand). P4 held: the map's body (the borrowed walk, QUA-005, BOD-040) doubles as run 600's walk and gives the
  doubler the particle's mass.

**(b) The slab (H2 failed in its numbers; its form held; P2 held).**
- Proven: a solution not nought that dies out on both sides exists exactly when |1 − m₀ − W| < 1 < |1 + m₀ − W|
  (`bound_mode_iff`); the other hand (the adjoint rule) exactly when |1 + m₀ − W| < 1 < |1 − m₀ − W|
  (`bound_mode_iff_right`). For m₀ > 0: |W| < m₀ < 2 − W and |2 − W| < m₀ < W (`bindsL_iff`, `bindsR_iff`);
  never both (`not_both`).
- So the particle (W = 0) binds for 0 < m₀ < 2, not only below 1 (`physical_binds`); its other hand never on this
  slab. Run 602's doubler has W = 2·1·(1/2) = 1 and binds neither hand for any m₀ at all (`doubler_never_binds`).
  With a coefficient r (doubler W = r) the doubler stays off every slab with m₀ > 0 exactly when r ≥ 1 (`threshold`):
  one is the least coefficient that works, not the only one.
- Run 601's doublers W = 2, 4, 6 belong to the cubic net, not to this walk (which has one doubler). With W = 2
  the other hand binds for every 0 < m₀ < 2 (`cubic_doubler_right_binds`); run 601 looked at one hand only. Here a hand is which of the two rules a mode obeys; the cubic doubler's own hand is not folded in, so which physical hand that mode carries is not shown (second read). At W = 2 both factors are negative: the bound mode alternates in sign storey by storey.
- Computed: the recursion over 49 values of m₀ and 9 of W agrees with the criterion, 406/406 (one hand) and
  403/403 (other hand), points within 0.06 of an edge left out. Zero modes of D_L on a ring of 80 storeys
  (wall and anti-wall): W = 0: one pair, one hand at the wall, the other at the anti-wall; W = 1: none,
  smallest singular value exactly 0.5; W = 2: one pair, the other hand at the wall; W = 4: none.

**(c) The mismatch share (H3 held; P3 held).**
- Proven: the mean over the eight neighbours of (1 − cos(p·h))/2 is (1 − c_x c_y c_z)/2 (`mismatch_mean`), and
  (1 − cos θ)/2 is the share of the difference in an event of two between the amounts 1 and e^{iθ}, squares as
  shares (`diff_share`). Values: 0 at 0, 1/2 at (π/2)³ and (−π/2)³, 1 at (π,0,0) (`mismatch_values`).
  Whole bits laid as the doubler's square wave disagree with exactly four of eight neighbours at every place
  (`bit_share_doubler`).
- Computed: whole bits (b = [cos(k·x + 0.3) ≥ 0] on the body-centred sites of a box of side 48) give the same
  at the four points and at (π/4, π/4, 0) (all quarter-turn phase differences), but 0.3333 against 0.25 at
  (π/3, 0, 0) and 0.35 against 0.3402 at (0.4, 0.7, 1.1). So d is a mean of difference shares (sin² of half the
  phase difference), not a count of disagreeing bits; "latch" and "disagree" are chosen to give it. Neighbour by neighbour the two agree only at whole quarter turns, but the means agree on more: wherever one coordinate is a quarter turn both are 1/2, for instance at (π/2, 0.7, 0.3) (second read, computed); they differ at generic momenta.
- By hand: W = 2·r·d = r·(1 − csym), one minus the field's step (`Tick.csym`). The coefficient r is free; one is
  the threshold of `threshold`.

**(d) Runs 603, 604 (P6 held for 603; 604 undecided).**
- 603, computed on 48³: U₊ alone 2 classes at 0 and 2 at π; U₊U₋ (the walk then its mirror) 8 classes at 0 and
  8 at π; U₊U₊ 4 classes at 0 and at π a whole surface (2096 grid points within 1e-12). More closings, as 603 said.
- 604, computed on 32³, my reading of its mixer (second hand the conjugate, as `DiracWalk.step`; S_h shifts the
  first hand by e^{ik·h} along the four body-centred directions): cube points within 0.05 of quasi-energy 0 / π:
  θ = 0: 8 / 8; π/8: 8 / 0; π/4: 4 / 4; π/2: 8 / 8. Not the "many scattered hits over surfaces" of 604. The
  construction is under-described in the notebook; not reproduced, not chased.

**(e) The map's line walk with the turn flipped on a stretch (P5 held).** Ring of 240 places, stretch 60..179 with
−θ, θ elsewhere (WAL-160's mirrored rule). θ = 0.4: the plain walk has no state with |E| < 0.38 or |E − π| < 0.38;
the mirrored one has exactly two at E = 0 and two at E = π (to 1e-15), and each pair has half its weight within
20 places of each edge: one state at 0 and one at π held at each edge. The plain walk with the edge flips has the
same (it is conjugate to it, WAL-160). θ = 0.15: the same count, 2 and 2. Textbook-known for split-step walks
(Kitagawa and others, 2010; Asbóth 2012); our probe on the map's walk. Second read, own code: the decay of |ψ|² per place is (1 − sin θ)/(1 + sin θ); in the symmetric frame the chiral operator σ_y resolves each quasi-energy into one state of each sign, +1 at one edge and −1 at the other, the same at 0 and π; unequal turns of opposite sine hold the states too, a turn of the same sine does not; a single flipped back-going amount on one link of the plain ring holds one state at 0 and one at π. So the states sit wherever the turn's sine changes sign; nothing here is special to a horizon.

## Slips

- My first slab check used 60 storeys with a 1e-6 cut, which blurred the edges (378/406); redone with 20000 storeys
  (406/406). The first zero-mode count used a 1e-8 cut and missed the m₀ = 0.5 modes (singular value 4e-8); relaxed
  to 1e-4. The first run failed on JSON encoding. The run writes the register's variables as literals (8 neighbours, r = 1) instead of reading them by name through `sims/params.py`, and results.json has no `variables_used` (second read).
- The tower's: run 600 counted the cube (corrected by 602). Run 601 used the cubic net's W = 2, 4, 6 and one hand
  only. Run 602's range "any m₀ in (0,1)" is narrower than the rule gives, (0,2); and its doubler, W = 1, binds for
  no m₀, so "the doubler does not bind" holds trivially and needs no bound on m₀.

## Limits

- The slab rule and its other hand are put in (Kaplan's form, as run 601); nothing derives the storeys as an extra
  direction or W as how a walk feels the term. The pair at quasi-energy π is not treated on the slab.
- The hands are read from the exact reparametrisation (and computed from the Jacobian); the sign is a convention,
  the opposite hands are not.
- 604 is my reading of the construction. The line probe: one ring size, two turns.
- Grids: 48³ for (a) and 603, 32³ for 604, box of side 48 for the bit count.

## What it is and is not

It is: runs 600 to 602 on a solid footing as exact statements about the map's own body move; the binding rule as a
closed form; the mismatch share traced to its definition. It is not: a construction of the term in the machine;
anything about gates (none of runs 600 to 604 uses a gate); anything about the storeys being a direction.
