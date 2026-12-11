# run2188: a bigger body in more frames (9 Dec 2026)


A subagent's run to a brief. Files: `predictions.md` (written before `run.py`), `run.py` (about 1 min, under
200 MB; `PYTHONPATH=. .venv/bin/python sims/run2188/run.py > sims/run2188/out.txt`), `out.txt`, `results.json`,
`err.txt` (timing only), `draft_record.json`. Nothing outside `sims/run2188/` touched; no registry, no git.
Labels: the tick's frame (CRY-1885), standard order, five places, 20 nucleon roots; objects copied from run 2175.
Exact integers. 11 checks; 1 fails (a prediction, below).

## Searched first
`registry.py find frames nucleus window` (CRY-1929, CRY-1875, CRY-1874, CRY-1883, CRY-1930, CRY-1934, CRY-774,
CRY-768), `registry.py find capacity frames`, `seen.py "more frames"`, `seen.py "frames grow size"` (nothing).
Read: CRY-123, CRY-774, CRY-1520, CRY-1564, CRY-1612, CRY-1929, CRY-1874, CRY-1934, `notes/NUCLEUS.md`,
`notes/DECK-PLAN.md` ("our bet: nickel-56 is what fits into four frames"). On file: one closed four in one frame
(CRY-1875); clusters on 2, 3 and 7 neighbouring levels with pair sums, least = a chain of one linked pair
(CRY-1929); a chain wound by the tick (CRY-1934); fours with each root used at most k times (CRY-1874, on the
raster's places, not on levels); the day of 60 states in four frames (discussion, no record). Not on file: units
stacked in windows whose number grows with the body; capacity of k frames under a body condition.

## Setting
    affine root (a, m) = a + m delta,   L_t(a, m) = m + sum_{s<=t} g_s(a),   g_s(a) = <W^s a, theta>
    B_same(a, b; d) = sum_{t <= 30, L_t(a) = L_t(b)} g_t(a) g_t(b),   d = m_a - m_b     (CRY-1929's (c))
Exclusion = distinct affine roots; the affine tick is a bijection, so this holds at every tick if at the start.
B_same is the only pair criterion that sees levels other than by copies (exchange pairs minus links is blind to
them, CRY-1929). Unit = a closed four, its four members started in one frame (CRY-1875's alpha).

## Results (computed, exact)
1. Reproduced: B_same >= 0 for like kinds, <= 0 for unlike; roots 4 or more levels apart never share a frame;
   the free chain (linked pair alternating up the levels) is -6(A - 1), now checked to A = 12.
2. The unit. Internal B_same of the 30 one-frame closed fours: -6 (12 fours), -3 (4), 0 (14); e_alpha = -6,
   against -18 for the free chain at A = 4. Over a day a one-frame four touches 5 or 6 frames (8 and 22 fours),
   a single nucleon 4 or 5 (ten each).
3. Bonds between two units by level offset s (least over the 900 pairs of fours):
       s = 0 (disjoint fours in one frame): +12 at best (never attractive)
       s = 1: -18,  s = 2: -18,  s = 3: -3,  s >= 4: 0 exactly.
   **Two alphas in one frame always cost; they bind only on different frames, one or two apart.**
4. Chains of n units at spacing s (dynamic programme, every choice of fours, n <= 16):
       s = 1: -6, -27, -48, -69, -96, -117, -141, ... -354 (n = 16); steps settle at -24 a unit (with -21 now and then)
       s = 2: steps -18, -12 alternating (period two units): -15 a unit on average
       s = 3: steps -9, -9, -6 (period three units): -8 a unit
       s = 4 (windows disjoint; also the 8-frame window): -6 n exactly, the units' own value, nothing more.
   With free placement (one unit a level at most, any gaps, n <= 12) the least is exactly the s = 1 chain:
   **the body takes one more frame for each alpha by itself.** Binding per nucleon saturates at
   -24/4 = -6, the same slope as the free chain; but the free chain is still lower at every n, by 18 to 24
   (n = 3: -48 against -66; n = 12: -258 against -282). So the units are not forced by B_same.
5. A = 5 and Be-8: a nucleon added within 3 levels of a unit binds (least -9 at d = +-1, +-2): A = 5 bound, as
   measured it is not. Be-8 as two units: -15 beyond its two units at s = 1 (bound), -3 at s = 3, 0 at s = 4.
   At s = 4 every n alphas sit exactly at threshold: right for Be-8 (measured unbound by 0.09 MeV of 56.5), wrong
   for C-12, O-16 (bound by 7.3 and 14.4 MeV beyond their alphas; textbook masses, used as a guide only).
6. Capacity of k frames (levels 0..k-1), k = 1..16, nucleons (a kind = half):
       R0 distinct affine roots:                 20k                      a kind 10, 20, 30, ...
       R1 disjoint closed fours, each in one frame: 16k (4 fours a frame)  a kind 8, 16, 24, ...
       R2 closed fours across frames (root <= once a level): 16, 40, 60, then 20k   a kind 8, 20, 30, 40, 50, ...
       R3 whole day inside the k frames:          0, 0, 0, 10, 30, 50, ... (ticks 0..29), 8, 28, 48, ... (0..30)
       R4 R3 with closed fours:                   0, 0, 0, 8 (0), 28 (24), 48 (44), ... then +20 a frame
   Jumps are 16, 24, then 20 a frame for good. The 8-frame window: R2 160 (80 a kind), R1 128, R3 88 to 90.
   Magic numbers met a kind: 8 (R1, R2 at k = 1), 20 (R2 at k = 2), 50 (R0, R2 at k = 5, as 10k), 82 (R4 with
   ticks 0..30 at k = 12, as 10k - 38). None is a jump; 2, 28, 126 never appear.

## Predictions: held and failed
- Held: P1.1 (s >= 4 bond 0; all n alphas at threshold), P1.2 (s = 3 least -3), P1.3 (saturates, a line),
  P1.4 (units bind less than the free chain), P1.5 (A = 5 bound in the window, at threshold outside it),
  R0, R1 (4 disjoint fours a frame, 16k), R2 (16, 40, 60, 20k), R3 with ticks 0..29 (10, 30, 50, ...), P3.
- FAILED: the window of a unit is 5 or 6 frames, not 4 (a nucleon alone touches 4 or 5).
- FAILED in the letter: P2 said no capacity meets 82; R4 (ticks 0..30) meets 82 at k = 12 because it climbs by 10
  a frame from 12; there is no jump there, so it is not a closure. Kept as what it is, not called a coincidence.
- Not predicted: two units in one frame always cost (+12 at best), and free placement puts one unit a frame.

## Slips
- First draft of the predictions said the unit's window is "0..-3 with the day's end"; it is wider because the
  four members drift at different times. No code slip found.

## Limits
- One criterion (B_same). Others that see levels (co-presence) bind everything (CRY-1929) and were not redone.
- Units are one-frame closed fours; members with free offsets inside a unit were not tried here. Free placement
  allowed at most one unit a level (two in a level cost at least +12 as a pair, but a mixed arrangement was not
  searched).
- Capacity R4 counts fours by root multiplicity only; that each four's members sit within four frames is not
  imposed. R2 for k > 4 is attained by tiling blocks of 2 and 3 levels (by hand, from CRY-1874's k = 2, 3).
- No energies in MeV; the measured excesses are a guide only.

## What is NEW relative to the records
- Relative to CRY-1929: units (closed fours) stacked over a number of frames that grows with the body, and free
  placement of units; the bond between units by offset (+12, -18, -18, -3, 0); that the least arrangement of n
  alphas is one a frame; that it binds at the free chain's slope but above it. CRY-1929 had only free nucleons on
  2, 3, 7 levels.
- Relative to CRY-1874: the multiplicity k there is here the number of frames (a root once a level), giving
  capacity 16, 40, 60, 20k; one frame holds 4 disjoint fours (oxygen-16), not 5.
- Relative to CRY-1520 / CRY-1564 / CRY-774: a body's own window over a day is 5 or 6 frames for an alpha (4 or 5
  for a nucleon), not 4; the 8-frame return adds nothing as a unit (units 4 or more frames apart do not meet).
- Relative to the discussion's "day of 60 states in four frames" (DECK-PLAN): the count of a whole day inside k
  frames starts at k = 4 with 8 or 10 nucleons and then grows by 20 a frame; no step at 56.

## Next step (one)
The units stay a line because every criterion is a sum over pairs and pairs on the stack are one-dimensional in
level. The one thing not tried that could make a shell is a bond between three: a unit on one frame with a pair
on the next, counted where the summed root is itself a member (CRY-1929's open lead). Compute that three-body
count for the one-a-frame chain of alphas found here and see whether it is bounded (saturates) or picks a size.
