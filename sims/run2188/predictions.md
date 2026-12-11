# run2188: predictions (written before run.py; 9 Dec 2026)

Question (9 Dec): one frame is light-like, four frames a body; bigger nuclei do not fit in four frames.
Has a bigger body been put in MORE frames, a number that grows with its size, the four-frame unit kept whole?

Setting (as run 2175 / CRY-1929): tick's-frame labels, standard order, five places, 20 nucleon roots (10 p, 10 n),
30 closed fours. An affine root is (a, m) = a + m delta; a frame is a level m. Running level over the day
L_t(a, m) = m + sum_{s<=t} g_s(a), g_s(a) = <W^s a, theta>. Exclusion = distinct affine roots (the affine tick is
a bijection on affine roots, so distinct at the start means distinct at every tick).

Bond criterion used for (1): B_same (CRY-1929's (c)), the only pair criterion that sees levels other than through
copies: B_same(a, b; d) = sum over the ticks t of the day with L_t(a) = L_t(b) of g_t(a) g_t(b), d = m_a - m_b.
Exchange pairs minus links is blind to levels (CRY-1929), so it cannot tell windows apart; it is reported only
as a check. Negative = bound.

## (1) Stacked windows

Unit = a closed four with its four members in one frame (CRY-1875's alpha), at base level o_i = s i.
Window of a unit = the frames its members touch in a day: predicted 4 (0..-3 with the day's end).
Spacings s = 4 (windows disjoint), s = 3 (the natural overlap: one frame shared, the end of one day's window is
the start of the next), and s = 2, 1 for completeness.

- P1.1 s = 4 (and any s >= 4, so also the 8-frame window): the bond between units is identically 0, because two
  nucleon roots started d levels apart share a frame only if |d| <= 3 (CRY-1929: the running difference stays in
  -3..3). So B(n units) = n e_alpha exactly; binding per nucleon is constant (saturates trivially at the alpha's
  value); beryllium-8 sits exactly at threshold (measured: unbound by 0.09 MeV of 56.5, so this one is right);
  carbon-12 and oxygen-16 also sit exactly at threshold (measured: bound by 7.27 and 14.44 MeV beyond their
  alphas): FAIL predicted for everything past Be-8.
- P1.2 s = 3: bonds only through the rare meetings at a running difference of 3 (18 + 18 of 11,400 pair-ticks):
  the least bond between neighbouring units small, 0 or -3.
- P1.3 s = 1, 2: neighbouring units bind; each unit has a bounded number of partners (those within 3 levels), so
  the least total is linear in n and binding per nucleon saturates (approaches its limit as 1/n), but the units
  sit in a line: a chain of alphas, no shell.
- P1.4 Against the free chain: the least cluster with no units imposed is the linked pair alternating up the
  levels, e = -6(A - 1) (CRY-1929, A <= 6); I predict the alpha chains bind LESS than that (e_alpha per four is
  above -24), so the units are imposed, not forced by B_same.
- P1.5 A = 5 (a unit plus one nucleon on any level): bound (an unlike neighbour sharing frames gives a negative
  B_same) unless the nucleon is kept in its own window (|d| >= 4), where it is exactly at threshold.

## (2) Capacity of k frames, k = 1..16

- R0: distinct affine roots only: 20 k (10 k a kind). Linear; no magic.
- R1: body = disjoint closed fours, each four in one frame: k x (most disjoint closed fours on one level).
  Five are not attained (CRY-1874), so I predict 4 a level: 16 k (8 k a kind): 8 a kind at k = 1 (oxygen-16,
  doubly magic) and nothing magic after.
- R2: body = disjoint closed fours whose members may sit on different frames of the window (each root at most once
  a level, i.e. at most k times): 5k fours is the counting bound, attained at k = 2, 3 (CRY-1874), so for every
  k >= 2: 16, 40, 60, 80, ..., 20 k nucleons; a kind: 8, 20, 30, 40, 50, ... Hits 8 and 20 (oxygen-16, calcium-40)
  and 50 only as 10 k at k = 5; misses 2, 28, 82, 126.
- R3: footprint: a member counts only if its whole day (30 states) stays in the k frames. From the discussion
  (DECK-PLAN): 10 roots span 4 frames, 10 span 5. Prediction: 0 below k = 4, then 10, 30, 50, 70, ... (20 a
  frame), a kind 5, 15, 25, ... No magic number.
- R4: R3 with closed fours: a little below R3; no magic number.
- P2: no capacity or jump shows 28, 82 or 126; the only hits are 8 and 20 (a kind) at one and two frames, and 50
  by linearity.

## (3) The 8-frame window (a place's full return, CRY-774) as the unit

- P3.1 Units 8 frames apart never share a frame: zero bond, as s = 4.
- P3.2 Capacity of one 8-frame unit: R2 160 (80 a kind), R1 128 (64 a kind), R3 about 90. Not 82, not 126.

## Overall prediction
Giving a body more frames, in proportion to its size, makes binding per nucleon saturate only in the trivial
way (units apart do not touch, or touch their neighbours in a line); the frames add capacity linearly, 20 a
frame, and no shell closure beyond 8 and 20 comes from counting frames.
