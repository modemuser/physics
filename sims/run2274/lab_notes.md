# Run 2274: a body spread over k frames, and the meeting counts of left with right

Explore mode, one round, pure mathematics on E8. Proposed (12 Dec): the day is fixed and repeats, so a heavier lepton is not
a longer day; the picture is that an electron fits in one frame, a muon needs two, a tau four (a body is four frames, 3 and 1).
The coordinator's hand checks (targets, not derived): (a) multiplicative, k frames multiply the mass by k:
N_k = 240 - c - ln k / ln lambda_12, muon = 2 lambda^20 m_e (c = 19.99 + 18); (b) additive, m = lambda^-(240 - c) with
c = 18, 41, 53 for e, mu, tau (extra frames adding 23, 12 and 0). Here: what the structure itself gives.

## Searched first
`registry.py find` (muon; generations turn four; turn of four generations frame; lepton mass generation muon; frames
body muon tau; stack level fires frame) and `seen.py` (muon tau frames; lepton generation mass count).
On file: CRY-1575 (left meets right on 18 ticks of the day, tick's frame, every pair alike), CRY-1468 and CRY-1470
(C4 = s_theta s_8 s_7 carries the copies round; the four copies' day sums differ by one: the ladder F..F+3),
CRY-1512 (C4 turns a frame's vector on the four links), CRY-254 (copy 4 sits one frame on), CRY-674 (the helix of
the families gains one frame per round), CRY-1875 and CRY-1976 (bodies over frames of the stack: a body of n alphas
takes n frames), CRY-1980 (frames multiplied on a null link), CRY-1378 (no triple of whole numbers up to 30 with one
constant reaches the lepton gap ratio: whole-tick gaps cannot match to the measured precision), CRY-702/710 (the
day's volumes at 11, 20, 28 links: the muon at k = 19.988 on its class polynomial), CRY-843/HL-76 (Koide with
2/9: ratios to 3e-5, a reading). Runs 2271 to 2273. Nothing on file counts meetings over several frames.
New here: meeting counts of left with right over k frames, three ways.

## Definitions (put in for this run; written before running)
Meeting of a with c on tick t: M_t = <W^t a, c> = -1 (a's turned root and c add to a root), t = 0..29, standard order.
m(a, c) = #{t : M_t = -1}. Electrons from `chain.electrons` (tick's frame: 10 left x 5 right; old: copies 1..4).
- D1, frames by the turn of four C4 (the body as four frames, CRY-1470): frame i holds C4^i of the pair.
  'both': c_k = sum_(i<k) m(C4^i e_L, C4^i e^c); 'left': m(C4^i e_L, e^c); 'right': m(e_L, C4^i e^c).
  Also with i only over the distinct images (C4-orbit of size 1, 2, 4), so a body in an orbit of two has two frames.
- D2, holons on the screen: left at holon x, right at the neighbour x + h, h one of the ten ring chronons +-h_j
  (`screen.five_chi`). They meet across the link on tick t when W^t e_L + h + e^c is a root: left, link and right
  close a square through the two holons, as a + c a root closes a triangle on one holon. Two variants: the link
  fixed, or the link turned with the holon (W^t h). Per link count m_h; c_2 = 18 + m_h (a body on two holons), etc.
- D3, frames as levels of E9's stack: the left starts in frame 0 at t = 0 and its frame moves as
  level_(t+1) = level_t - g_t(e_L) for all t (past and future; it drifts by -f(e_L) a day). The right sits unturned in
  frame n. m_n = #{t in Z : M_t = -1 and level_t = n}, finite when f != 0. A body in k frames: the right in frames
  0, 1, ..., k-1 along the left's drift; c_k = sum of m_n over those frames.
Rejected: a k-day window (the day does not lengthen); turning both partners by the tick (<W^t a, W^t c> is constant).
For each: N_add = 240 - c_k; N_mult = 240 - c_k - ln k / ln lambda_12; against e 222.02, mu 199.05, tau 186.89
(c = 17.98, 40.95, 53.11 additive; c_2 = 37.96 and c_4 = 47.13 or c_3 = 48.38 multiplicative).

## Predictions (before running)
1. D1, old labels: C4 carries e_k to e_(k+1) and e^c_k to e^c_(k+1) (it carries the copies), so 'both' gives partial
   sums of the per-copy counts 12, 15, 12, 15 (run 2273): never 18 at k = 1. Fails as a route to 18/41/53.
2. D1, tick's frame: C4 does not commute with W, so C4^i e_L is no longer a left electron in the tick's labels; the
   turned pairs meet on 6 to 18 ticks; all fifteen electron roots in orbits of size 4. 18/41/53 only by chance (< 10%).
3. D2: counts across a link lie in a few classes, mostly multiples of 6 (0, 6, 12, 18); 23 does not occur, 12 may.
4. D3: per day the left drifts by |f| = 3 frames and meets 18 times, so on average 6 meetings a frame: c_k grows
   about 6 a frame and c_1 is near 6, not 18. Fails for the electron; the increments do not shrink as 23, 12, 0.
5. No definition gives 18, 41, 53 or the multiplicative pattern without a choice made after seeing numbers.

## Results (exact integer arithmetic, `physics.frames_body`, under a second; `out.txt`)
Fact on the way (tick's frame): the five right partners e^c are exactly the day's five chronons `screen.five_chi()`
(f = -6 each). First pass of D2 counted the link -h = -e^c as a meeting on all 30 ticks (h + e^c = 0, no second holon):
a slip, those ticks are now excluded.

| definition | tick's frame (50 pairs) c_1..c_4 | old labels, same copy (copies 1..4) c_1..c_4 |
|---|---|---|
| D1 both turned | 18 always; c_2 in {24..48}; 27 patterns, e.g. (18,42,72,96), (18,30,38,50) | (12,27,39,54), (15,27,42,54), (12,27,39,54), (15,27,42,54) |
| D1 left turned | (18,42,72,96), (18,30,36,60), (18,36,54,72), (18,42,48,60), (18,48,66,96), (18,24,24,30) | (12,24,36,46), (15,33,42,54), (12,32,56,68), (15,35,50,80) |
| D1 right turned | (18,36,54,72) x20, (18,33,45,54), (18,30,42,54), (18,27,39,54), (18,33,45,57), (18,30,36,48), (18,30,42,57) | (12,42,66,84), (15,25,40,60), (12,24,36,56), (15,27,36,48) |
| D2 link fixed | per link (four links not the right itself) 6, 12, 12, 6; on +h_j always 0: ordered c = 18, 30, 42, 48, 54 | per copy (+h then -h): (18,18,18,6,6,0..) / (15,15,0..) / (10,2,2,2,2,2,4,4,4,4) / (0..,6,6,6,6,6) |
| D2 link turned | each pair meets across exactly two links, 18 ticks each: c = 18, 36, 54 | (12,6,30,6,12,0..) / (6,6,6,6,6,0..) / (4,2,4,4,4,2,10,2,2,2) / (0..,15,15,0,0,0) |
| D3 stack levels | m_n = 6 in every frame: c_k = 6k | m_n = m/f exactly: 2, 3, 3, 5 per frame (f = 6, 5, 4, 3): c_k = 2k, 3k, 3k, 5k |

C4 orbits (tick's frame): left electrons 2 fixed, 1 in an orbit of two, 7 in orbits of four; rights 2 fixed, 3 of four.
Pairs: 4 fixed (c = 18 for all k), 2 in an orbit of two (c_2 = 48: the second frame meets on all 30 ticks;
N_add 192, N_mult 189.01), 44 in orbits of four (N_add at k = 4 spread over 144..210, N_mult over 138.03..204.03).
Old labels: every electron root in an orbit of four; C4 carries e_k to the next copy's e and e^c to e^c (all images
electrons), so 'both' is the partial sums of the per-copy counts 12, 15, 12, 15; c_4 = 54 for every start.
Targets: additive c = 17.98, 40.95, 53.11; multiplicative c_2 = 37.96, c_4 = 47.13 (or c_3 = 48.38).
- Additive 18/41/53: no definition, no pair. 41 occurs only at k = 4 (two D1-both pairs: (18,28,32,41), (18,27,31,41)).
- Multiplicative: c_2 = 38 occurs (4 D1-both pairs of orbit four: (18,38,58,76), (18,38,44,64), (18,38,46,58),
  (18,38,46,52)) but none of them has c_4 near 47 or c_3 near 48 (76, 64, 58, 52; 58, 44, 46, 46). c_4 = 48 (N_mult
  186.03 against 186.89) occurs in six other pairs whose c_2 is 28 or 30. No single pair gives both.
- Closest sights (post hoc, not results): old labels 'both' from copy 2: N_add 225, 213, 198, 186 for k = 1..4,
  i.e. mu at three frames and tau at four within about one tick, the electron 3 ticks off (a factor lambda^3 = 2).
  D2: the total over a pair's links is 54 = 3 x 18 in both variants (N = 186), and c_3 = 42 with the link fixed.

## Verdicts
1. Confirmed: old labels, C4 turns the electrons into the next copy's; c_1 = 12 or 15, never 18. No 18/41/53.
2. Half: C4 mixes the tick's-frame kinds (only 14 of 150 images are again a left with a right electron), counts of
   turned pairs 0 to 30 a frame; but the orbit sizes are not all four: 1, 2 and 4 all occur (the one, two, four
   frames are there as orbit sizes). Their counts do not follow: the orbit of two gives c_2 = 48, not 41 or 38.
3. Half: link counts are multiples of 6 (0, 6, 12, 18; old labels also 2, 4, 10, 15, 30); 23 never occurs; 12 occurs.
4. Confirmed, and exactly: a frame of the stack holds m/|f| meetings, the same in every frame (6 in the tick's frame):
   spreading over levels dilutes the day evenly; no shrinking increments.
5. Confirmed: nothing gives 18, 41, 53 or the multiplicative pattern for one pair without choosing after the numbers.

## Koide
Koide with phase 2/9 gives gaps of 22.97 and 12.16 ticks of lambda_12 (book, constants.tex; a reading). Any additive
rule gives whole-tick gaps and cannot meet these to Koide's 3e-5 (CRY-1378). The multiplicative rule's k = 2 gap is
(c_2 - c_1) + 2.987 = 22.99 for c_2 - c_1 = 20 (0.5 per cent in the mass ratio, worse than Koide by about 100), and
no pair then gives the tau. No conflict with Koide; nothing here competes with it.

## Slips and limits
Slip: D2's degenerate link (above), found and removed before reading results. Limits: the standard order only; one
meeting rule (M_t = -1, left turned); D3's frames 0..k-1 along the drift with the right unturned; holons without the
screen's window (run 2272's shares not applied). Computed exactly; the readings (which definition is a body over k
frames) are put in. One round: not chased.

## Addendum (coordinator, 12 Dec): the chronon, the electron, the neutrino, two chronons meeting
Tick's-frame labels (reading A) only; in the old labels the five chi are a u of copy 4 and four roots of the
"triplet or 10_6" kind, so none of this holds there.
- chi = e^c (charge +1, day sum -6) and -chi = the right-handed electron (charge -1, day sum +6), for all five chi:
  the chronon with its opposite is the right-handed electron and its antiparticle. The neutrino is not -chi.
- Triangle: for the 30 left electrons e_L meeting a chi (product -1), e_L + chi + x = 0 with x always a left
  neutrino root (kind L, charge 0): left electron, chronon, neutrino close a triangle; the third side is the root with
  the Higgs's charges (CRY-1575). Likewise nu_L + chi + x = 0 with x a left electron root.
- Two chronons: chi_i - chi_j is a root for all 20 ordered pairs, every one a neutral singlet (nu^c/singlet): where a
  chronon meets the opposite of another, a chargeless, colourless weak singlet appears. chi_i + chi_j is not a root.
- The five chi sum to -b, day sum -30 (CRY-1676).
- Which roots the rings of two and three leave untouched (P2 r = 0, P3 r = 0, exact, tick's frame):
  neither ring: +-chi (e^c, the right-handed electron; 10) and the 20 neutral singlets chi_i - chi_j;
  ring of three only: the right-handed quarks (u^c, d^c and opposites; 90) and the 6 gluons;
  ring of two only: the lepton doublets L (and opposites; 40) and the 2 W;
  both rings: the quark doublets Q (and opposites; 60) and the 12 X.
  Ring of two = weak, ring of three = colour, root by root, with no exception.
- Slip in the coordinator's reporting (12 Dec): "the right-handed electron is the chronon" was said as a discovery.
  It is not one. The tick's-frame labels are defined from the tick's parts (colour = ring of three, weak = ring of
  two, Y = the day sum / 6), so a root with no part in either ring and day sum -6 is labelled e^c by definition, and
  the day's five chi are such roots (CRY-1676, run 2255). The ring table above is likewise the labelling read back,
  a consistency check, not a new result. What the addendum adds beyond the definitions: the triangle
  e_L + chi + nu_L = 0 (30 cases) and chi_i - chi_j being the 20 neutral singlets.
