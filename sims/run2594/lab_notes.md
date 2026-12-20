# Run 2594: gravity entangles two bodies (the hbar G corner of the cube)

Owed cell: `cheatsheet.CUBE["hbar G"]`, "gravity entangles two bodies (CRY-099: no test) ... owed: two walkers, each in
the other's clock N". Module `physics/quantum/gravity_entangles.py`; the chapter is its tests,
`physics/tests/quantum/test_gravity_entangles.py`.

Words: a body is at one place. The observer's grid of joint possibilities holds two possibilities for each body's place
(observers may not agree on which). "Each in two places" is quoted only as the published setup's wording.

## Searched first

- `registry.py find gravity entangle`, `find two bodies two places`, `seen.py gravity entangle`, `seen.py BMV branch phase`.
- Old map (Lean): QUA-033 the yardstick; QUA-038 adopted, the turn follows the clock inside each possibility; QUA-042 at
  rest, first-order clock, m_a m_b t Sum+- 1/d; GridAtRest both_in_full_counts_twice / pull_twice; GridInTime (one count
  s.U + U.K.U/2, no_sharing_before_arrival); GridStep (the end piece); GridPaths (a walk in a given count is a sum over
  paths); HorizonShows and ReadOrGrid (one amount for all keeps a product; as read breaks one link a step and momentum);
  QUA-069, QUA-085 parked; QUA-058; BOD-014 / QUA-004 the turn angle m N (put in).
- New map: CRY-099 open (a top-down template in Lean, demoted 30 Nov); CRY-445/446/447 its archive. No test in the
  package; the COW test (H-093) has the rest phase m N.
- New here: the old statements checked against the package's own objects (gravity.clock, gravity.static_acceleration,
  gravity.u_of, the net's average and gravity.net_green_box, the 1D walk of walk.dirac1d_omega), and the two published
  targets reached by two walkers.

## Course of the run

1. First pass (before the brief changed): predictions written, then two walkers on a line, the coin turning by m N in
   the clock of the other's possibility. Found: Delta within 1 per cent of Newton; the first guess for the remainder
   (law averaged over the density times the motion factor) was wrong at the 1 per cent level: the right first-order
   law is the clock read by the walked state itself, psi^+ sigma_x psi (the coin's turn), and what is left is of second
   order in the source.
2. Brief changed (owner): tests first as the chapter, ported old-map statements and the two published targets, each
   checked on the package's objects; the walk is one check, not the frame; the modem's words, not the old ones; a body
   is never in two places. The test list was written and seen red (ImportError) with the module moved aside, then run.

## Predictions (first pass, kept) and outcome

1. Each possibility, pair once: Delta_walk = lam m_a m_b T Sum+- 1/d to a few per cent. HELD (2.9 per cent at lam = 1,
   T = 300). Remainder against the density law times <sin m cos k / sin w>: predicted below 0.1 per cent: FAILED
   (1.4 per cent); against the law read by the walked state (sigma_x): 1.1 per cent, second order (0.3 per cent at lam/4).
2. Twice: Delta doubles. HELD (exactly on the clock; 5 per cent on the walk).
3. One amount for all (mean): bitwise product, concurrence at rounding. HELD (Delta exactly 0.0).
4. One link a step: bitwise product until the front meets the light cone, t* = ceil((d_min - w + 1)/2) = 39. HELD
   exactly. Late law to a few per cent: FAILED as stated, 11 per cent at T = 600 (packets spread and fall); against
   the walked law 3.8 per cent, second order (1.2 per cent at a quarter of the source).
5. Concurrence |sin(Delta/2)|: holds up to a mark C^2 - sin^2(Delta/2) = 0.054 (lam = 1), 0.005 (lam/4): the walker
   falls towards where the other is, so the possibilities' shapes carry a little of the other's place. Second order.

## The chapter (tests), per statement

| # | statement | source | here |
|---|---|---|---|
| 1 | yardstick: product iff Delta whole turns; C = |sin(Delta/2)|, purity (3 + cos Delta)/4 | QUA-033 | holds up to the fall's mark (second order) |
| 2 | one amount for all keeps a product | QUA-038 consequence (HorizonShows); target hit Marletto and Vedral 2017 | holds, exactly and bitwise on the walk |
| 3 | one amount for each shares; one body's tie |cos(Delta/2)|/2 | QUA-038 consequence (HorizonShows) | holds (walk within 0.03) |
| 4 | as read keeps momentum only on the average | ReadOrGrid | holds exactly with gravity.static_acceleration |
| 5 | own parts drop, rest m_a m_b t Sum+- 1/d | QUA-042 | holds at first order; the package's clock gives Delta lower by 1 - M/(2d) |
| 6 | pair once is Newton's pull, both in full twice | QUA-042 (GridAtRest) | holds at first order (exact factor 2; slope -> M/d^2) |
| 7 | Newtonian phase G m_a m_b T/hbar Sum+- 1/d | target hit Bose et al. 2017 | holds, 2.9 per cent on the walk |
| 8 | one count: half of what is read, readings agree, pair part | GridInTime | holds on the package's net (rounding) |
| 9 | no sharing before arrival, one link a step | GridInTime | holds exactly (clock) and bitwise (walk) |
| 10 | end piece, tick by tick | GridStep | holds on the net's average (symmetric) |
| 11 | walk in a given clock is a sum over paths, each turned by its reading | GridPaths | holds, with the sign of the coin's label: a path on the mirror label reads the clock with the opposite sign |

## Beyond the rest rate (formulas, test 13)

motion 1 - v^2/2 (walk: clock on the mass only) against 1 + 3 v^2/2 (the package's isotropic form with its ruler);
clock's second order 1 - G m/(2 c^2 d); one link a step, relative d/(cT) (the delay alone cancels, Sum+- 1 = 0; what is
left depends on how the possibilities were made); the pair counted twice, a factor 2. For the published proposal's
parameters these are (hbar/(m sigma c))^2, G m/(c^2 d), d/(cT): all far below its phase's resolution.

## Slips

- First set of tests had a docstring "PUT IN" in the module: it reads config (walk_turn_in_clock), test_config passes.
- `corrections()` first used a sympy series of acos at 1 (NotImplementedError); replaced by the series of 1 - cos w.
- The old repo's path in a test header tripped tools/check_forbidden.py; cited by Lean file names only.
