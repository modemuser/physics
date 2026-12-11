# run2175: the second unit: clusters of nucleon roots with members on neighbouring levels of the stack (9 Dec 2026)

A subagent's run to a brief. `predictions.md` (closed before `run.py`
was written), `run.py` (about 9 min; `PYTHONPATH=. .venv/bin/python sims/run2175/run.py > sims/run2175/out.txt`;
`--k2only` gives the two-level part in 30 s), `out.txt` (614 lines), `results.json`, `err.txt` (progress lines only),
`draft_record.json` (a list of two drafts). Nothing outside `sims/run2175/` touched; nothing filed; no git; nothing
fetched; run 2174's `results.json` and the ground-state table only read. 9 checks, none failing.
Labels: the tick's frame (CRY-1885), standard order, five places, 20 nucleon roots. Exact integers.

    affine real root (a, m) = a + m delta;   <(a,m),(b,m')> = <a,b>;   <delta, .> = 0
    link <a,b> = -1,  exchange pair <a,b> = +1,  null pair a = b, m != m'  (difference (m - m') delta)
    |S|^2 = 2A + 2(EX - LK) + 4 NULL,      S_affine = S + m(S) delta
    running level L_t(a, m) = m + sum_{s=1..t} g_s(a),  g_s(a) = <W^s a, theta>      (CRY-1875's convention)
    c(a,b;d) = #{t <= 30 : L_t(a) = L_t(b)},   B_same(a,b;d) = sum over those t of g_t(a) g_t(b),   d = m - m'

## Searched first
`registry.py find` and `seen.py`: 'levels of the stack' (CRY-1910, CRY-1911, CRY-1925, CRY-1926: each names it as
not done), 'affine roots cluster' (0), 'alpha + delta' (0), 'frames apart' (CRY-230, CRY-263, CRY-841: none on
clusters), 'imaginary root' (19: E10/E11 multiplicities), 'null root photon' (0), 'co-presence same frame' (0).
On file: CRY-1875 (one closed four started in ONE frame), CRY-1910 (B over the whole day), CRY-1926 (one level:
beside a closed four exchange - links >= 0). Nothing on clusters with members on different levels.

## Tested
Clusters = Z proton and N neutron nodes, distinct as affine roots, on K = 2 levels {0, 1} (all 27 nuclides, every
cluster: up to 23 million a nuclide), K = 3 {-1, 0, 1} (the same, up to 750 million), and for criterion (c) the
whole window K = 7 {-3..3} for A <= 6 (up to 3 thousand million). Value = sum over pairs; e(Z,N) = least value;
thr = least e(fragment) + e(fragment) over splits in two; bound iff e < thr; states = distinct values below thr.
Criteria (a1) EX - LK; (a2) EX - LK + 2 NULL; (b) minus co-presence of pairs; (b-all) ticks with all in one frame;
(c) B_same; (d1) S in the places' lattice; (d2) all pairs orthogonal or null. And the brief's form F: clusters
holding a closed four, Delta_F = least value - the four alone (the rest counted as free nucleons).

## STRUCTURE
**1. The setting.** Products do not see levels. So links and exchange pairs on the stack are those of the finite
parts, and the ONE new thing in the pair algebra is the same root on two levels (a null pair, product 2). No
nucleon root is the opposite of another, so no pair of members sums to a multiple of delta. Exclusion on the stack
= distinct affine roots: a slot holds one nucleon root per level, capacity 20 per level (20 K on K levels).
delta is central for sums: S_affine = S + m(S) delta, so 'closing through delta' puts no condition on levels.
- Two nucleon roots started d levels apart: the running difference stays within -3..3 (+-3 on 18 + 18 of 11,400
  pair-ticks), so members more than 3 levels apart never share a frame. The same root on two levels never does.
- Co-presence c(a,b;0): like kinds 6, 12, 18 (orthogonal) or 6..24 (exchange pair); unlike 3..15; a proton and
  neutron of ONE slot (product +1) share a frame on 15 ticks at d = 0 and at d = +1, never otherwise.
- B_same is never negative for like kinds (0, 3, 6, 9) and never positive for unlike (0, -3, -6); the slot twins
  have B_same = 0 at every offset. A linked pair (p + n = h) reaches -6 at d = -1, 0, +1, +2.
- CRY-1875 reproduced (162 / 378 / 360 of 900). Per four, all in one frame on 3, 6 or 9 ticks (12, 12, 6 fours);
  with free offsets 6 or 9 (20, 10 fours): offsets lift no four above 9 of 30.

**2. The criteria.**
- (a1), (a2) are blind to levels: the stack enters only through copies. With a null pair free (a1) the least
  clusters are ONE linked pair copied up the stack: p and n of a link on k and l levels have k l links and nothing
  else: e = -1, -2, -4 (d, t, He-4 on two levels), -6 at A = 5 and -9 at Li-6 on three. 'Helium-4' is then a
  doubled deuteron, not the closed four. With a null pair at its product (a2) a copy costs 2 and nothing changes
  from one level (t, He-3, He-4 unbound even).
- F with (a1), as predicted by hand: beside a closed four a copy a' of a member has all products 0, and a root r of
  the other kind linked to a (pattern (1,0,0,-1)) has 0 with the four and -1 with a': Delta_F = 0 at A = 5 (both),
  -1 Li-6, 0 He-6 and Be-6, -2 Li-7, Be-7, Li-8, B-8, 0 He-7, B-7, +2 (K = 2) He-8, C-8, and **-2 for Be-8**.
  But against the four AND the rest held together, Delta_F2 = Delta_F - e(rest) = **0 for all 14 nuclides** at K = 3
  (0 or +2 at K = 2): beside a closed four the rest reaches exactly its own value and nothing more. The four stays
  inert on the stack; F(a1) only says whether the REST is bound as a cluster with copies (d, t, He-3, four: yes).
- (b) pairs: co-presence is never negative: everything is bound, dineutron and A = 5 included (e = -15, -54, -108,
  -180, .., -504). (b-all), greatest number of ticks with ALL members in one frame: 30; 15 (pn) 24 (nn); 12; He-4
  12 (H-4 9); A = 5 9; Li-6, He-6 9; Li-7, Be-7 9 (He-7 6); Be-8 9 (Li-8, He-8 6). Clusters holding a closed four: 9
  alone, 9 with one, two, three (Li) or four (Be-8) more. Falls slowly, no notch at 5 or 8; the same at K = 2, 3.
- (c) B_same. On two levels it looks like run 2174's R12: d, t, He-3, He-4 bound (He-4 one value, -15 against -12),
  all of A = 5 at threshold (-18 = -18), Be-8 at threshold (-30), nothing above He-4 bound. **This does not survive
  the window.** K = 3: A = 5 bound (-21 < -18), Li-6 bound (-27 < -24), Li-7 .. Be-8 at threshold. Whole window
  (A <= 6): the least cluster is a chain of ONE linked pair up the stack, p on levels m, m + 2, .., n on the odd
  levels between: each neighbour pair gives -6, e = -6 (A - 1): -6, -12, -18, -24, -30. Every A is bound by one more
  -6, A = 5 included (He-6, Be-6: -27 against -24). F with (c): Delta_F < 0 for all 14 (K = 3), A = 5 by -6.
- (d1) S in the places' lattice iff N = Z, with copies as without (checked on all multisets with a root at most
  twice, A <= 8). (d2) one block on the stack: copies give one-block sets above four: at K = 2 a four with copies of
  its members: A = 5 (2 orbits), Li-6 1, He-6 2, Li-7 1, Be-8 1 (the same four twice); at K = 3 more.

**3. Excited states that differ only in frames.** (a1), (a2): no candidate (blind to levels). (c), the least finite
multiset over all placements against the two-level threshold: d, t, He-3, He-4 exactly one value below it, so no
frame-excited state there; Li-7, Be-7 none below (unbound); Li-8, Be-8, B-8, C-8 one each (-33 against -30).
(b): 4 to 18 values below threshold everywhere. Not 'one for Li-7, Be-7, Li-8 and none below'.

**4. What a change of level sheds.** (a, m) - (a, m') = (m - m') delta: fixed by every tick (thirty zeros: no
bits), product 0 with every root and itself: null, no charge. It is not a real root, so not a lone chronon in one
frame ((a, m), norm 2); it is the sum of the two halves of any of the 120 chronons k levels apart,
(a, m) + (-a, k - m) = k delta. Run 2172's two readings are different things: a mover (real root, norm 2, 12 bits
a day, changes the finite set a -> a + m) and at E12 the shedding of one link's frame. k delta is neither.
By hand, not computed: the root space of k delta in E9 has dimension 8.

## GUIDE: against run 2174's measured table (27 nuclides, A <= 8; nothing fitted)
| criterion | K = 2: class, count of 27 | bound 13 | K = 3: class | misses (K = 2) |
|---|---|---|---|---|
| (a1) EX - LK, null 0 | 19, 19 | 5 | 15 | He-4 2 states; He-6, Li-6, Li-7, Be-7, He-8, Li-8, B-8 unbound |
| (a2) EX - LK + 2 NULL | 17, 17 | 3 | 17 | t, He-3, He-4 and the same seven unbound |
| (b) co-presence of pairs | 5, 2 | 5 | 5 | everything bound with 5 to 40 states |
| (b-all) all in one frame | 10, 10 | 10 | 10 | = the baseline (never 0) |
| (c) B_same | 17, 17 | 3 | 15 | d, t, He-3 2 states; the seven unbound |
| (d1) N = Z | 16, 16 | 3 | - | n, p, t, He-3, the N != Z ones; Be-8 bound |
| (d2) one block on the stack | 10, 10 | 4 | 6 | A = 5 and Be-8 get states |
| baseline: exactly one state | 10, 10 | 10 | 10 | the 14 unbound; Li-7, Be-7, Li-8 |
| run 2174's best, one level (R12) | 20, 20 | 6 | | the seven bound above He-4 |
Four plus rest, bound or not, the 14 nuclides with Z, N >= 2, A = 5..8 (7 bound, 7 not):
F(a1) **11** (misses He-6, He-8, Be-8), F(a2) 7, F(b) 7, F(c) 7 (K = 3: every one bound; K = 2: misses He-5, Li-5,
Be-6, He-7, B-7, He-8, Be-8); against the four and the rest together (F2): a1 7, a2 7, b 7, c 4 to 7.
(c) on the whole window, the 15 nuclides with A <= 6: 7 (K = 2 gave 10, K = 3 8 on the same).

## The one question, plainly
**No.** No criterion here gets lithium and keeps both A = 5 and Be-8 unbound.
- F(a1) is the nearest: lithium (Li-6, Li-7, Be-7, Li-8, B-8) below zero and A = 5 at zero, but Be-8 below zero
  too, He-6 and He-8 not; and it is not binding of the rest TO the four (Delta_F2 = 0): it is the rest's own value.
- (c) keeps A = 5 and Be-8 at threshold only while the levels are held to two; with the window open it binds
  every A by a chain. Not applied to A = 9..16 (the brief asks that only for a criterion that passes).
- Every criterion is a sum over pairs, and on the stack a sum over pairs is lowered by copying one good pair up
  the levels: a linked pair is worth the same whether its partner is a new root or a copy.

## READING (kept apart)
Levels add copies, and copies add nothing a closed four can use: the four is inert on the stack as on one level.
Shape (the agent's): what the stack offers is a chain (one linked pair alternating up the levels, -6 a step for
(c), k l links for (a1)); a chain has no shell, so it cannot know 5 or 8. If lithium is a four and a pair on
neighbouring levels, the bond is not a pair sum of these four kinds. What a level change sheds is k delta: 'a
chronon pulled k frames apart' and the papers' lone chronon are different objects in E9; which is the photon is
a reading the structure does not decide here.

## Predictions: held and FAILED
Held: the setting (only copies are new; delta central); F(a1) nuclide by nuclide (11 of 14, misses He-6, He-8,
Be-8; Li-6 -1); (a2) nothing below zero; (a1) general: doubled deuteron as He-4; (b) binds everything; no notch
in C_all; (c) binds A = 5 (on the open window; on two levels it does not); d1 iff N = Z; d2 gives A = 5 and Be-8
one-block sets; no criterion passes; no frame-excited pattern; the shed object.
**FAILED**: (1) 'a four should reach more than its offset-0 value, 9 to 12 of 30': the best is 9, already reached
at offset 0 by six fours. (2) '(a1) general fails A = 5 (bound)': on two levels A = 5 sits exactly at threshold
(-4 = -4), bound only from three levels. (3) offsets were taken to matter only within +-2: the range is +-3.
Not predicted: Delta_F2 = 0 for all 14; the chain -6 (A - 1); (c) on two levels imitating R12; slot twins with
B_same = 0 at every offset.

## Slips
- First pass crashed twice (a transposed matrix; the offset table too narrow for seven levels); fixed, rerun whole.
- Added after seeing the first pass, no criterion changed: the stricter threshold F2 and section 8 (the whole
  window for (c)), because sections 3 and 5 showed two levels do not exhaust the placements.
- `out.txt` section 5 uses the two-level least cluster and threshold; with section 8 its Li-8/Be-8 line is only a
  sign that the window was too small.

## Limits
- Standard order, five places. Sums over pairs only; four criteria of the brief, not a search.
- K = 2 and K = 3 hold the START levels to a window; the result depends on it for (c) ((b) and (a) do not change
  class). The whole window was done for (c) only and A <= 6; for A = 7, 8 the chain is expected, not computed.
- The running level uses CRY-1875's convention (bits g_1..g_t); core's other convention shifts a pair's offset.
- States counted as distinct values, not orbits (d2: orbits of finite multisets). One least cluster per nuclide
  in section 5. Measured side as run 2174 (its limits apply). No hostile read.

## New relative to which record
CRY-1875 had one closed four with all four started in one frame (162/900). New: free offsets (best 9 of 30, no
gain), co-presence and B_same of every pair at every offset, C_all for every (Z,N) with A <= 8.
CRY-1926 had 'beside a closed four exchange - links >= 0' on one level and asked for the stack. New: on the stack
it goes below 0 (a copy and a root linked to it) but never below the rest's own value (Delta_F2 = 0); the least
clusters of every pair-sum are copies of one linked pair; (c) is window-dependent; the shed object k delta.
CRY-1910: B over the whole day; B_same is its restriction to shared frames (sign fixed by kinds).

Next computation: a quantity that is NOT a sum over pairs on the stack: the closed threes through delta's
neighbours, i.e. triples (p, m) + (n, m') = (h, m + m') with the place itself a member of the stack at that level
(CRY-1900's 'link that lies in a triangle'), counted for a four on one level and a pair on the next.
