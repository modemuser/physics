# Run 1723: two readings of the family angle 2/9 side by side (R1 per whole tick, R2 per third = per family step)

Exploration, 1 Dec 2026. Floats (1e-15) and exact integers/fractions. No Lean, no hostile read. Nothing in registry/, MAP.md, map.html, the working rules, PREMISES.md edited; no git; nothing published. Folder `sims/run1723/` was free (`ls`). The measured Koide numbers (206.768, 16.817, 3477.2, delta = 2/9) are a GUIDE from measurement, never a result and never fitted. Per our instruction, adopted sentences are working guesses: "contradicts BOT-126 as worded" is NOT counted against a reading; both are run on equal terms.

Code: `lib23.py` (run 1704 `partB.py` lines 1-80, unchanged: the 1024-dimensional stack, K = M_R Phi8 M_L^+, rest band), `t1.py` (A), `t2.py` (C iii; builds on `sims/run1718/t6.py`, `lib18.py`, `sims/run1717/lib17.py`), `t3.py` (B algebra and the exact shares of theta); results `t1_results.json`, `t2_results.json`.

## Searched first
`registry.py find BOT-126`, `find two ninths`; `seen.py per third`, `seen.py angle each third`. Read: BOT-126/119/125 (and BOT-135, BOT-343 by the hits), runs 1718, 1717 (notes), 1704, 1698 (notes + code), 1697, 1694 (notes), `FamilyTriangle.lean`, `FamilyHelix.lean`, `ThirdsOnLinks.lean` headers. Found already on the map: run 1694 table (R1 "a frame is one radian", R3 "observer tick = family step, alpha omega = 2/9 a step, 3 steps": flux 2/3, hits the guide) and run 1697 "adopted still: kappa = 2/3 per frame (2/9 per step)"; run 1718 D(i) (BOT-126 read per tick gives delta = 2/27: ratios 39.1, 3.6). So the two readings were each met before, never side by side on one code. BOT-135: for the first p ticks of a stream with k ones the MEAN of (x - omega)^2 is alpha omega: a mean per stream element. BOT-343: a line of T layers carries 2/9 only with counts T/3, 2T/3.

## Which phase each earlier run used (read from code)
* Run 1698/1704 (`Fmat`): F has phase exp(i kappa pitch gshift(e)) on the step from e; on the copy-1 orbit gshift = (0, 1, 0), sum 1 (printed in t1). So kappa is the phase ROUND THE THREE-CYCLE (the twist), all of it sitting on the one advancing step; gauge-equivalent to kappa/3 on each step. Run 1704 B uses kappa = -nu with nu = 2/3: cycle phase 2/3, i.e. delta = nu/3 = 2/9 per step. That is R2 (and the "triangle delta = 2/9 directly" variant is the same thing: in `FamilyTriangle` u = e^{i delta} sits on each of the 3 events, eigenvalue 1 + sqrt2 cos(delta + 2 pi j/3); cycle phase 3 delta). Checked: sv(K) = lambda_j^2 with lambda_j = 1 + sqrt2 cos(nu/3 + 2 pi j/3), max rel diff 2.4e-13 (nu = 2/3) and 2.2e-15 (nu = 2/9).
* In 1704, nu is also the walk's rest phase per tick (`ph(nu)`), kappa = -nu "the family step advances proper time by one". So "cycle phase = rest phase per tick" is already built in; R1 and R2 differ only in the value of nu: R1 nu = 2/9, R2 nu = 2/3. There is no third variant (cycle phase 2/9 with delta = 2/9 per step is inconsistent: cycle phase = 3 delta).
* Run 1718: abstract cycle with twist nu: same eigenvalues. Run 1717: P~^3 = T^-1 (so the tick's phase is the cycle's). FamilyTriangle: delta per event.

## Predictions (written after reading the code, before running t1 to t3)
* P1: 1704 as run is R2 (cycle phase 2/3). P2: R1 gives mu/e 3.56, tau/mu 39.1 (1718's numbers). P3: isotropy is exact-by-construction for both (kappa carries no k); only the plain walk's cubic spread (3.5 percent at |k| = 0.1) shows. P4: Q = 2/3 for both. P5 (C iii): P^ = P~ e^{i mu X}: tick rest phase 3 mu on one family and a second-order number on the other two, for both mu; a variant putting the turned meetings X_j = P^j X P^-j in the three thirds in order telescopes to P~^3 e^{3 i mu X}, so ALL 16 states get +-3 mu (degenerate). P6 (B): cumulative-share steps sum to 2/9 for any order of thirds.

## Results

### A. The stack (t1; kappa = -nu, m = 0.07 put in as in 1704)
| | nu (cycle = rest phase per tick) | delta per step | sv (3 families) | mu/e | tau/mu | tau/e | Q |
|---|---|---|---|---|---|---|---|
| R2 (as 1704) | 2/3 | 2/9 | 0.0016281, 0.336646, 5.661726 | 206.7703 | 16.81805 | 3477.473 | 2/3 (1e-15) |
| R1 | 2/9 | 2/27 | 0.041695, 0.148588, 5.809717 | 3.5637 | 39.0995 | 139.34 | 2/3 (1e-15) |
Deviation from guides (206.768, 16.817, 3477.2): R2 +1.1e-5, +6.2e-5, +7.8e-5 (relative); R1 -0.983, +1.325, -0.960 (i.e. mu/e 58 times too small, tau/mu 2.3 times too big). Q = 2/3 is an identity of the triangle for any delta, so it does not tell the readings apart.
Isotropy (d omega/dk at rest, five directions, branch 0/1/2): R2 along x, (1,-1,0), z: <= 5e-14; along s_1, s_2: -3.1e-6, -3.1e-6, -2.5e-6; R1: <= 5e-14 along x, (1,-1,0), z; along s_1, s_2: -1.06e-5, -1.06e-5, -4.9e-6. The nonzero (s_1, s_2) values are the plain walk's cubic term (h = 0.01 finite difference of an odd cubic), not a family effect. |k| = 0.1, 12 random directions: omega(k) - omega(0) spread (max-min)/mean about 3.5 percent in the plain rest band for both (R2: 0.001557 to 0.001613; R1: 0.005365 to 0.005553: 3.4 percent); family branches shift in step (R2 branches: 0.001587, 0.001586, 0.001315; R1: 0.005465, 0.005460, 0.002514). Isotropic by construction in both; no difference found.
Self-consistency omega_n(rest) - nu (kappa = -nu vs kappa = -omega_n): R2: 8e-9, 3.5e-4, 0.0931; R1: 1.9e-5, 2.4e-4, 0.238. Neither is self-consistent for the heavy branch; R1 worse (the heavy branch's mass angle m sigma = 0.41 against nu = 0.22).

### B. Shares by hand (t3, exact fractions; assumptions stated)
Working description W: a step of the angle = (share of ticks)(share of bits) = alpha omega, alpha + omega = 1; nothing at all-bits or all-ticks.
(i) Applied to a whole tick: tick angle alpha omega = 2/9; if the angle is additive in the thirds, each third 2/27 (assumption: additivity). Sum of thirds = tick by construction. Round trip of three family steps = tick phase: yes (P~^3 = T^-1).
(ii-a) Applied to each third separately with the shares that hold DURING that third, a third being a pure tick-third or a pure bit-third: shares (1,0) or (0,1), product 0 in each third, sum 0. Same for "one third is the tick's, two the bit's" and the reverse (alpha omega is symmetric). So W applied literally at the pure shares gives nothing: it cannot fix per-third angles (W says nothing happens at all-bits or all-ticks).
(ii-b) Each third carries the shares of the place (1/3, 2/3), i.e. the shares are a property of the place and a third is one full event: each third alpha omega = 2/9, tick 3 alpha omega = 2/3. Sum of thirds = tick by definition of the tick as 3 events. Equals omega (the share of bits) only for alpha = 1/3 (3 alpha (1 - alpha) = 1 - alpha; solutions 1/3 and 1): a coincidence of the number 3 with the shares, not a structure (cannot be told from "an angle omega per tick").
(ii-c) Shares counted cumulatively (angle as a state function alpha_j omega_j of the shares so far), steps = increments: sequences with one tick-third and two bit-thirds (or the reverse): after the thirds the products are (0, 0, 2/9) for bbt and ttb, (0, 1/4, 2/9) for the other four orders; increments (0,0,2/9) or (0, 1/4, -1/36); the SUM is 2/9 for every order (telescoping; P6 hit); individual thirds are order dependent, not equal. This is R1-compatible, but gives no equal per-third angle.
(iii) General alpha: R1 tick alpha omega, third alpha omega/3; R2 third alpha omega, tick 3 alpha omega. At (1/2, 1/2): R1 tick 1/4, R2 tick 3/4.
Which makes the thirds add to the tick: both, each by its own bookkeeping (R1 divides, R2 multiplies). Which makes the three-step round trip equal the rest phase: both, since in the construction the rest phase is defined as the cycle phase. The algebra alone does not choose: the choice is whether "a tick" in W is the whole tick (R1) or one of the thirds (R2).

### C. Structure that does not use 2/9
(i) FamilyHelix, exact (t3, integers; E8 form on root coordinates). P is order 3, <theta,theta> = 2, N theta = theta + P theta + P^2 theta = (6,9,12,18,15,12,8,4) = omega_6, <theta, N theta> = 4, <N theta, N theta> = 12, <theta, P theta> = 1. Pitch per family step in units of the full translation: exactly 1/3 (gshift pattern 0, 1, 0, mean 1/3; the one frame advance per round). Shares from the roots, two kinds. (a) Run 1694's counts: one of three steps advances the frame: (1/3, 2/3) as step counts, a mean per step. (b) NEW here (exact, by hand and integer check, not predicted): the single step's shift theta splits into a part along the arrow (fixed space of P) and a part in the A2 plane: squared norms 2/3 and 1/3 of <theta,theta> (|N theta/3|^2 = 4/3 of 2; follows from <theta,P theta> = 1, i.e. theta and P theta at 60 degrees); product of the two shares 2/9, per family step, with no tick and no phase involved; cos^2 phi = 2/3 for the angle phi between theta and the arrow. Does product or ratio enter per step or per cycle? The structure gives the share 1/3 per step and 2/3 per step as exact counts or norm-shares, both per step; the 2/9 as a PRODUCT of the two shares is a per-step quantity in (b). Not given: that a phase (radian) equals this product; kappa, the phase per frame, stays free (run 1697). So the helix supplies (1/3 per step) exactly; R2 reads the second factor 2/3 as the phase per advancing frame (= omega); R1 reads kappa = alpha omega as the phase per frame and per step it is then (1/3)(2/9). Both put one number in. Lean towards R2 only in this sense: the product 2/9 shows up natively per step in (b) and (a), the mean per element in BOT-135/343 is per layer of the line, and the layers of the helix are the family steps; if layer = third, that is R2. If layers are whole ticks (three ticks make the line) it is R1-like per tick with tick = step, as run 1694's R3. Not decided here.
(ii) Run 1717/1718 P~^3 = T^-1: on the j = 0 branch phase(P~) = -phase(T)/3. At rest IIa has T(0) = 1, so the walk's rest phase per tick is 0: neither 2/9 nor 2/3 appears. NOT FOUND HERE: a rest phase value from the walk.
(iii) P^ = P~ e^{i mu X} (t2, 1718's X, the random orthogonal W in the 8-dim null space; rest phases are W-independent):
| mu | tick = P^^-3, rest phases | same X in each third |
| 2/9 | +-0.666667 (4 + 4 states, 3 mu), +-0.042419 (4 + 4 states, 3 arccos(-cos mu/2) - 2 pi) | one family at 2/3, other two at 0.0424 |
| 2/27 | +-0.222222 (3 mu), +-0.004748 | one family at 2/9, other two at 0.0047 |
Ratios 0.6667/0.0424 = 15.7 at mu = 2/9; 0.2222/0.004748 = 46.8 at mu = 2/27 (a pair of numbers, no third family, so no Koide set: the three families do not get three phases).
Variant: the turned meetings X_j = P~^j X P~^-j in the three thirds in order, A_j = P~ e^{i mu X_j}, tick A_2 A_1 A_0 = P~^3 e^{3 i mu X} (checked 3e-16 and 1e-16). Rest phases: +-3 mu on all 16 states, i.e. ALL families get a rest phase, the same one, 2/3 (mu = 2/9) or 2/9 (mu = 2/27); degenerate, no hierarchy. On the axis cos Omega = cos 3 mu cos phi_T (3e-16). The meeting-then-step order gives the same; the REVERSED index order (X_2, X_1, X_0) gives back the split 3 mu / second-order (order matters: the hand). Here the sum of the per-third angles is the tick's rest phase and "delta = mu" (per-step family phase equals the per-third meeting angle) in R2, "delta = mu = 2/27" in R1: again additive, no preference. The family hierarchy comes only from the separate flux kappa = -nu, not from the meeting.

## D. Table (no verdict by preference)
| reading | construction | put in | the three ratios (mu/e, tau/mu, tau/e) | deviation from guides | isotropy | what fails / what it supports |
|---|---|---|---|---|---|---|
| R2 per third | stack 1704, nu = 2/3 (delta = 2/9, kappa = -2/3) | nu = 2/3, m = 0.07, kappa = -nu | 206.7703, 16.8180, 3477.47 | +1.1e-5, +6.2e-5, +7.8e-5 | isotropic by construction; cubic spread 3.5% | heavy branch omega - nu = 0.093; nu not derived |
| R1 per tick | stack 1704, nu = 2/9 (delta = 2/27) | nu = 2/9, m = 0.07 | 3.5637, 39.0995, 139.34 | -98%, +132%, -96% | same | misses the guide by a large factor; heavy omega - nu = 0.238 |
| R2 | triangle delta = 2/9 directly | delta | same as stack (2.4e-13) | same | n/a | identical to stack R2 |
| R1/R2 | P^ = P~ e^{i mu X}, same X | mu | one family 3 mu, other two second order; 3 mu = 2/3 (R2) or 2/9 (R1) | no triple | n/a | only 2 phases |
| R1/R2 | turned X_j in thirds | mu | all 16 states 3 mu (degenerate) | no hierarchy | n/a | no family splitting |
| helix (structure) | 1/3 per step exact; 2/9 as product of norm shares of theta per step | none (kappa free) | n/a | n/a | n/a | supports "2/9 per step" as native count (R2 lean); phase value not forced |
| shares algebra | W per tick vs per third | additivity vs self-similarity | n/a | n/a | n/a | both close; pure-share thirds give 0 |
Structural tests and the readings: (A) numerically R2 only reaches the guide (a guide, not a test of the model); (B) neutral; C(i) leans R2 (per-step product native) but only if layer = third; C(ii) neutral; C(iii) neutral (additive in both).

## Failed predictions and slips
* Not predicted: the exact norm shares 2/3, 1/3 of theta (new lead, C(i)b); the order dependence of the X_j variant; the 1/4 middle increments in B(ii-c).
* Slip: first copy of partB.py (80+ lines) cut mid-function (IndentationError); the lib is lines 1-80. Slip: first t2 run failed on the import path (fixed).
* P3 partly: first-order d omega/dk is not exactly 0 along s_1, s_2 (3e-6, 1e-5) from the plain cubic term; the notes of 1704 said exactly 0 for the family part, which stays true.

## Limits
Axis and rest only for C(iii); constant random W; one pair type; m = 0.07 and kappa = -nu are 1704's put-ins; sv ratios are of the masses (sv = lambda^2) as in 1704; ratios are guides compared, nothing fitted; no hostile read; no Lean; no position-space form. NOT FOUND HERE: a derivation of nu (either value) from the walk (rest phase of IIa is 0); a three-phase split from the meeting; a reason to prefer a unit for "tick" in W.

## Put-ins (ledger)
nu (2/3 or 2/9), m = 0.07, kappa = -nu, M = 1 + (P + P^-1)/sqrt2, the copy-1 orbit, X (null space of 1718), mu (2/9 or 2/27). Nothing fitted.

## Checklist
- [x] searched twice; [x] code of 1698/1704/1718 read; which phase each used stated
- [x] A (both readings), B (algebra), C i-iii, D table
- [ ] hostile read; [ ] Lean (exact norm shares of theta is a candidate Lean lemma); [ ] decide layer = third
