# Run 2762: where the universe's 1920 comes from

## Searched first
- `registry/results/crystal.jsonl`: CRY-NEW-349 (1920 = 8 x 240 = 16 x 120 = |W(D5)|, a count match within H0's
  0.6 per cent), CRY-NEW-352 (the put-in, read from Planck's H0: 1919.8 +- 11.9), CRY-NEW-552 (run 2761: H0 reached
  with gravity_full_turn, not independent), CRY-576 (the walk on the 1920 light roots +-(n_j + e) of E12; the choice of
  steps is put in there), CRY-1102 and CRY-1135 (<W^15, H^6> of order 1920, explicitly W(D5)), CRY-645 (the last three
  simple roots of E12 permute the four links, S4).
- Package: `math.e8.weyl_order` (|W(E5)| = 1920 already guarded in tests/test_paper.py and
  tests/math/e8/test_series_overview.py), `observer.spacetime.null_links(12)` (the four null links, n_1 = -delta,
  orthogonal to E8), `math.e8.icosian.clocks_of_five` and `machine.tick.tick_matrix` (the clocks W, H).

## Tested
Three structural counts of 1920 from the package's own objects, and whether they are one fact:
1. |W(E5)| = |W(D5)| (the first five nodes, Bourbaki, are D5).
2. E12's light roots +-(n_j + e), j = 1..4, e in E8's 240 roots: norm 2 in E12's form, spacetime part null.
3. <W^15, H^6>: the tick's clock of two with the hub-less turn's clock of five.
One fact? Orbits of the parabolic W(D5) and of <W^15, H^6> on the 240 roots (and so on the 1920 light roots), and
whether either acts simply transitively there.

## Predicted (before computing)
- All three counts are 1920 (known from the records).
- The light roots: 1920 = 2 x 4 x 240 = 2 (n - 8) |roots(E8)| at n = 12; at E_n the same set has 480 (n - 8) members,
  so 1920 is E12's only because n = 12 (the observed three directions of space).
- <W^15, H^6> is conjugate in W(E8) to the parabolic W(D5) (same orbit sizes on the 240 roots: 40, 6 x 10, 8 x 16,
  12 fixed). Prediction: yes.
- Neither group acts on the light roots simply transitively: both act on E8's part only, so their orbits on the 1920
  are eight copies of their orbits on the 240, at most 40 long. So the three are NOT one fact by an action; they
  share a number. Prediction: nothing forces 1920 today; the target stays an expected failure.

## Added on the way (coordinator, the owner's guide, not a result): 1920 = 4^3 daleth = 4^2 beth
Predicted before computing: the tick w (nine reflections) acting on E8's part with the links fixed gives 64 free
rings of 30 on the light roots only if w has 8 free rings of 30 on the 240 roots. Prediction: E8's Coxeter element
does (it is regular, 240 = 8 x 30); the tick w, which is not E8's Coxeter element, may not.

## Results (computed, exact integers; tests/math/test_universe_count.py)
- |W(E5)| = |W(D5)| = 2^4 5! = 1920 = 16 x |W(E4)| = 4^2 beth (16 the orbit of omega_5; 5! = 120 = beth). As predicted.
- E12's light roots +-(n_j + e): 1920, every one of norm 2 (real roots whose spacetime part is null). At E_n the set
  has 480 (n - 8) members: 480, 960, 1920, 2400 for n = 10..13. 1920 is E12's because n = 12. As predicted.
- <W^15, H^6>: order 1920; it IS a D5 reflection group inside E8: its orbit of 40 roots is a D5 and the reflections in
  those 40 generate the whole group; it fixes a rank-3 space with 12 roots (an A3); orbits on the 240 are 40, 8 x 16,
  6 x 10, 12 x 1, exactly the parabolic W(E5)'s. So two of the three counts ARE one fact: the mixed clock group and
  |W(E5)| are the same group (a D5 reflection group, conjugate type checked by orbits and generation; conjugacy in
  W(E8) itself not proven, only the same orbit profile and the same kind). As predicted.
- Neither acts on the light roots with one orbit: orbits on the 1920 are eight copies of their orbits on the 240,
  the longest 40. The light roots and W(D5) share a number; no action found makes them one count. As predicted.
- The owner's 4^3 daleth: E8's own Coxeter element (eight reflections) has 8 free rings of 30 on the 240, so it cuts the
  1920 light roots into 64 free rings of a day, 1920 = 4^3 daleth. But the 64 is 2 (sign) x 4 (links) x 8 (E8's
  rings), not one 4 per direction of space; no order-4 element per space direction was found (only the S4 on the
  links, CRY-645, which is one 4). The tick itself (nine reflections, the package's w) is NOT free on the 240: rings
  15 x 6, 5 x 6, 10 x 4, 30 x 2, 6 x 2, 3 x 2, 2 x 1. And E12's product s_1 ... s_9 does not keep the light roots as a
  set (590 of 1920 stay). Prediction partly right: Coxeter yes, tick no. A reading, not forced.
- 1920 = 4^2 beth = 2^4 5!: holds as arithmetic and as orbit-stabiliser (|W(E5)| = 16 |W(E4)|); a reading of the
  same number, not a mechanism.

## Verdict
Nothing forces 1920. The target "the universe's count is a count of the structure" stays an expected failure.
Best lead: the light roots of E12, 1920 = 2 (n - 8) |roots(E8)|, because the Hubble sphere is spacetime's horizon and
spacetime is E12's complement: N = (one proton mass per light root) x (1/alpha_G)^2 would read the Hubble sphere's
count as Dirac's count on every light root. It is a reading: no step derives the Hubble sphere's mass from a sum over
light roots. Its weak points: the light-root set is a choice of steps (CRY-576 counts it as put in), and the 4^3
daleth split uses E8's Coxeter element, which is not the tick.
What would force it: a derivation of N = c^3/(2 G H m_p) as a sum over the walk's steps on E12 (CRY-576's walk), one
Dirac count per step.

## Slips
None found. The guards passed at first run (they are maths); the target is red as an expected failure.

## Limits
Conjugacy of <W^15, H^6> with the parabolic W(E5) inside W(E8) is shown by orbit profile and by being generated by
the reflections of a 40-root D5, not by an explicit conjugating element. Only the four null links of
spacetime.null_links were used; other choices of links were not tried.

## Added (coordinator, the owner's guide): the 16 is the hypercube's corners
The 16 of |W(E5)| = 16 |W(E4)|, the orbit of omega_5 (a D5 spinor, (+-1/2)^5 with an even count of minus signs in the
frame of the vector weights), maps one to one onto the corners (+-1)^4 of the package's hypercube over its four units
by dropping the fifth sign (test_the_sixteen_of_w_e5_are_the_hypercubes_corners), so 1920 = 16 beth = the hypercube's
corners x a year; a reading, not forced, since no step derives the Hubble sphere's count from it.

## Follow-up (16 Dec): the 1920 is an ansatz built from E8
The owner's call: a structural count chosen to reach a target is an ansatz, not a put-in. Config's `universe_combinations`
is now kind "ansatz" and its value is not typed: `config._weyl_order_e5()` returns `math.e8.weyl_order(5)`, the
W(E5)-orbit of omega_5 (16, the hypercube's corners) times |W(E4)| = 5! = beth, so 1920 = |W(E5)| = 16 beth; the
group the first five reflections generate, `math.e8.parabolic_group((1, 2, 3, 4, 5))` (new in the package, with
`math.e8.generated_group`, which this run's tests now use in place of their own closure), has that order.
Tests first: `test_ansatze.test_the_universe_count_is_an_ansatz_built_from_e8` was red (kind "put in"), then green.
Reaches (green, no expected-failure mark): `test_target_the_hubble_constant_from_the_package_is_plancks` (with the
gravity_full_turn ansatz) and `test_N_alpha_G_squared_in_newton_is_the_mass_of_the_hubble_sphere`. The choice was
guided by Planck's H0 (N alpha_G^2 = 1919.8 +- 11.9), so H0 is reached, not independently predicted. To find: why the
Hubble sphere counts |W(E5)| times Dirac's count. This run's target stays an expected failure: an ansatz is chosen,
not forced; its kind check now reads "neither a put-in nor an ansatz". test_config's put-in list widened to the
ansatz list for this name (its intent: put-ins and ansätze live in config with a price). Ledger: put in 55 -> 54,
ansätze 5 -> 6; the article's sum of kinds now includes the ansätze (it summed to 123 of 129 before).
