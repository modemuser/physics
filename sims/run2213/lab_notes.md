# Run 2213: Z3 (additivity over fine outcomes) from probability as a share of the machine's counts

9 Dec 2026. Asked through the measurement discussion: reduce the put-ins of run 2212's Born derivation (CRY-2026, CRY-2027), one premise
a run. This run: Z3. Exact arithmetic throughout (fractions, sympy, integer E8 matrices from `src/python/physics/`). One round,
4 s, 120 MB. Files: predictions.md (written first), run.py, out.txt, draft_record.json. No Lean file, nothing
outside this folder touched.

## Searched first
`registry.py find additivity share count`, `find reading count meetings two tables`; `seen.py additivity share of
counts`, `seen.py share of meetings probability count`, `seen.py frequency limit share ticks born`; then the records
by id and the Lean files. Found:
- **CRY-2026, CRY-2027** (run 2212): Born from envariance given Z0 to Z4; Z3 is
  $p_\Psi(A=k)=\sum_j p_\Psi(A=k, C=j)$; P3's events reach only dyadic rational weights, plus irrational ones.
- **QUA-035** (proven, `TopDown/Horizon/HorizonShows.shows_is_sum`): what the outside sees is the sum over the inside's
  possibilities, $(MM^\dagger)_{ii'}=\sum_j M_{ij}\overline{M_{i'j}}$. Its diagonal is Z3 on the WEIGHT side.
- **BOT-062** (proven, `TopDown/Floor/RegionChance.unif_real_eq_card`, `reading_chance`, `every_dyadic`, rests MARK, WRITES):
  on the old map's box the chance of a reading IS a count, (accepting patterns)/2^|S|. Additive by construction,
  dyadic only. The nearest Lean statement of "probability is a share of counts"; on the old map, gates' box.
- **EIN-003** (adopted): a reading is a count of meetings between the two tables. **QUA-096** (adopted): a mark needs
  a meeting. **QUA-089** (adopted): for a pair the one reading is where the two meet.
- **BOT-139** (open lead): a place's shares are long-run counts of the machine's stream; would be overturned by a
  Born frequency that needs true chance at a place.
- **CRY-1562 / CRY-1644** (computed / Lean `Physics/Tick/MeetingsOfTwo.meetings_of_two`): the meeting of two roots
  on tick t is $\langle W^t a, b\rangle\in\{-2,\dots,2\}$; over a day the meetings add to $f(a)f(b)$.
  `Physics/Tick/TickIsThreeClocks.W_pow_30` gives $W^{30}=1$.
- **QUA-023, QUA-074, QUA-112, QUA-116**: Born from a race of clocks (rates put in), and the bending by ties in whole
  ticks. **BOT-116, BOT-117** (proven): with a finite start a number that is not a fraction needs growth.
- **CRY-1829**: the outcome is determined with the hidden period-3 and period-5 parts; equal weight over hidden values.
Nothing on the map states Z3 as a consequence of counting, or asks at which grain ties are decided.

## What was tested (predictions.md, Q1 to Q6)
The definition: a tape is the list of meetings that made a mark in N whole periods, each with ONE finest label
$\ell_i\in\Omega$; for $E\subseteq\Omega$
$$p_N(E)=\frac{\#\{i:\ell_i\in E\}}{T_N}.$$

## Results

**A. The count lemma (by hand; checked exhaustively, 649,740 checks, 0 failures).** For disjoint $E_1, E_2$,
$p_N(E_1\cup E_2)=p_N(E_1)+p_N(E_2)$, $p_N\ge 0$, $p_N(\Omega)=1$; and for every coarse reading $g:\Omega\to K$
read off the SAME tape,
$$p_N^{\,g}(k)=\sum_{g(\omega)=k}p_N(\omega).$$
(All tapes of length 1 to 6 over four labels, all 15 coarse readings, all disjoint pairs.) Zurek's step is the
case $\Omega=\{(f(j),j)\}$, $g=$ forget C: $p(A=0)=\sum_{j<m}p(C=j)=m/M$ once each fine label has the same count
(that equality is envariance, Z0 to Z2, not Z3). **Proven by hand: Z3 holds by construction for a share of counts.**

**B. The tower's own tape (computed exactly).** $W^{30}=1$, smallest period 30, and $W^{t+30}=W^{t+60}=W^t$, so for
every pair of the 240 roots the tape $\langle W^t a,b\rangle$ over N days repeats the day:
$$p_N(E)=p_1(E)\quad\text{for every }N,$$
no limit taken. The coarse reading "sign of the meeting" is the sum of the fine shares of values 1 and 2 on all
57,600 pairs. Shares of a value among the 30 ticks: denominators {1, 2, 3, 5, 6, 10, 15, 30}; 1/3 and 2/3 occur,
1/4 does not. Among the meeting ticks only (value $\ne 0$; a pair meets on 0, 6, 10, 12, 14, 15, 16, 18, 20, 24 or
30 ticks a day) the denominators are {1, 2, 3, 4, 5, 6, 7, 9, 16}: 1/4, 1/9, 1/7, 1/16 occur. A reading: these are
shares of the tick's own meetings, not Born weights of any chronon; they show that the tower's counts give
non-dyadic rationals such as 1/3 directly, which P3's amplitudes never do (CRY-2027).

**C. Ties in whole ticks (computed exactly; per-tick firing, M fine outcomes each with chance q a tick).**
- Ties dropped (or split evenly) AT THE FINEST GRAIN: the tally of a coarse outcome is the sum of the fine tallies
  for any rates $q_1,q_2,q_3$ (difference 0, symbolic). With equal fine clocks the coarse share is exactly $m/M$ at
  every q, for 1/3, 1/4, 2/5, 3/4.
- The coarse race (a group fires if any member fires; ties decided between groups) bends:
$$\tfrac13:\ \frac{1-q}{3-2q}=\tfrac13-\tfrac q9-\tfrac{2q^2}{27},\qquad \text{ties split: } \tfrac13+\tfrac{q^2}{18};$$
$$\tfrac14:\ \tfrac14-\tfrac{3q}{16}-\tfrac{7q^2}{64};\quad \tfrac25:\ \tfrac25-\tfrac{3q}{25}-\tfrac{13q^2}{125};\quad
\tfrac34:\ \tfrac34+\tfrac{3q}{16}+\tfrac{7q^2}{64}.$$
- **The grain matters.** X and Y fire with q each: with X a finest label $p(X)=1/2$; with the same firing of X marked
  as two finer labels (each r, $1-(1-r)^2=q$),
$$p(X)=\frac{2(q+\sqrt{1-q}-1)}{3q+2\sqrt{1-q}-2}=\tfrac12-\tfrac{q}{16}-\tfrac{5q^2}{128}.$$
So: the share of counts never breaks Z3, ties or not, and with envariance's equal fine outcomes the ties cancel
exactly in Born. What survives of QUA-112/QUA-116 is a dependence on WHICH grain is finest. With "one meeting, one
mark" (QUA-096, EIN-003) there is no race and no tie at all; if a race is kept, its ties must be decided at the
mark's own grain.

**D. The quantum side (computed exactly, Zurek's fine state, all m < M <= 6).** $\Psi''=M^{-1/2}\sum_j
|f(j)\rangle_A|j\rangle_C|j\rangle_E$: (i) the A weight is the sum of the (A, C) weights: QUA-035's `shows_is_sum`
on the diagonal; (ii) A is a function of C on the support (a zero weight $(k,j)$, $k\ne f(j)$, is never marked);
(iii) reading C first (Lüders) leaves A's weights unchanged; (iv) A weight $=m/M$. Counterexample (1/3): a reading
of (A in the $\pm$ basis, C), which does not refine A's labels, leaves A's weights at $(1/2,1/2)$ against
$(1/3,2/3)$. So the premise that the fine reading REFINES the coarse one (same meetings, the coarse label a function
of the fine) has content.

**E. Periodic tapes give rational shares only (by hand).** If $\ell_{i+P}=\ell_i$ then $p_{NP}(E)=p_P(E)\in\mathbb Q$,
denominator dividing P. The irrational weights the events reach (CRY-2027: $3/8+\sqrt2/4$, $(3\pm\sqrt5)/8$,
$(5\pm\sqrt5)/8$) are the share of no periodic tape; nearest shares are off by about 0.005 to 0.012 at k/30 and 0.004
at k/120. Dyadic $1/2^k$ is an exact share of a period of 30 ticks only for k <= 1, of a frame (120) for k <= 3, of
all 240 roots over a day (7200) for k <= 5; 1/3 is exact for all three. (Run 2212's dyadic weights 1/2^k for
large k therefore need many periods in one count.)

## Verdict: is Z3 supplied?
**Yes, on rational weights, by counting; with three things still put in.** If a chance is the share of marked
meetings over whole periods (P1, EIN-003, QUA-096), Z3 is the cardinality of a disjoint union: proven by hand,
checked exhaustively, nothing else used. Still put in:
1. **One meeting, one mark, one finest label, and the coarse reading forgets.** The A reading and the (A, C) reading
   are readings of the same marked meetings, the A label a function of the (A, C) label. This is the
   non-disturbance part of Z3 (D's counterexample shows it is not empty) and it fixes the grain at which ties would
   be decided (C). It sharpens EIN-003 and QUA-096 (a reading is a count of meetings; a mark needs a meeting) rather
   than adding a concept, but neither adopted sentence says a mark carries the joint label.
2. **Zero weight, zero count** (used by Zurek's step, not by Z3): a label of zero amplitude is never marked. It
   belongs with Z0.
3. **A limit on a growing tape for irrational weights.** A periodic machine (the tick has period 30) gives rational
   shares only, so the irrational weights P3 and the icosians make need a non-periodic count: BOT-117's growth, or
   a limit of shares put in. This replaces Z4 (monotonicity) by a statement about the tape, but does not remove it.

The tie problem that broke the race (QUA-023) does not arise: there is no race in the count, and where a race is
kept with ties at the finest grain, ties are symmetric among Zurek's equal fine outcomes and cancel exactly.

## Failed predictions
- Q2: I predicted 1/4 would not occur as a share. It does not occur among the 30 ticks, but among the meeting ticks
  1/4 occurs, and so do 1/7, 1/9 and 1/16 (a pair meets on 14, 16 or 18 ticks a day). Not predicted.
- Q4, Q1, Q5, Q3 held as stated, including the coarse race $(1-q)/(3-2q)$ for 1/3 and a first-order grain
  dependence ($-q/16$).
- Q6 held in shape; "zero weight, zero count" was not in my list of three: it is used by Zurek's step, not by Z3.

## Slips
- A dead loop in section B (computing matrix powers into an unused name) was removed before the first run; no
  result changed.

## Limits
- The race model here is per-tick firing with chance q, a coarse group firing when any member fires; run 2212's
  table used coarse clocks with rates m/M and M - m over M. The two series are not comparable term by term; both
  show the same thing: the finite-step race depends on grouping.
- Section B's tape is the tick's meetings of two roots, the tower's own counting; nothing here identifies a
  chronon's reading (A = 0 or 1) with a particular label of those meetings. It shows periodicity and the
  denominators the counting offers, not Born on the tower.
- That the fine labels of Zurek's state have EQUAL counts is envariance (Z0 to Z2), not supplied here.
- Z3 by counting is close to a definition: the content moves into item 1 (same meetings, coarse forgets fine).
  In quantum terms that is non-contextuality for commuting readings.
- References (Zurek 2003, 2005) from memory, not opened; as in run 2212.

## NEW relative to which records
- **CRY-2026**: Z3 there is a premise; here it is a theorem of the share-of-counts definition, with item 1 as the
  residue. **CRY-2027**: its irrational weights are shown to be the share of no periodic tape; the dyadics need
  enough periods (1/2^k exact in a frame of 120 only for k <= 3).
- **QUA-023 / QUA-074**: the race is not needed for additivity; where kept, its ties must be decided at the mark's
  grain. **QUA-112 / QUA-116**: the bending by ties is a coarse-race effect; at the finest grain with equal fine
  outcomes it cancels exactly; what survives is grain dependence, $p(X)=\tfrac12-\tfrac q{16}-\dots$ (new).
- **QUA-089**: the reading at the meeting is what makes "same meetings" (item 1) natural: A's reader and (A, C)'s
  reader count the one place where the records meet; not forced by it.
- **QUA-035**: its `shows_is_sum` is Z3 on the weight side; the count side is new here, as is the counterexample
  of a non-refining reading.
- **BOT-062**: the old map's Lean "chance = count / 2^n" is the same move on the gates' box (dyadic only); here on
  the tower's tick, period 30, with non-dyadic shares.

## Lean statement draft (text only; for the queue)

```lean
/-! Z3 from counting. Rests on: TOWER, COUNTS, MATH (MEETINGS for the reading of a chance as a share).
Shows: the share of a label set on a tape is additive; a coarse reading of the same tape is the sum of fine shares;
a tape of N whole days of the tick has the shares of one day; an irrational number is the share of no tape.
Does NOT show: that a chronon's reading is such a tape (one meeting, one mark, the joint label in the mark);
that fine labels have equal counts (envariance); a limit on a growing tape. -/

open Finset

variable {Ω K : Type*} [DecidableEq Ω] [DecidableEq K] [Fintype Ω]

/-- The marked meetings of a run, each with its finest label. -/
def share (tape : List Ω) (E : Finset Ω) : ℚ := ((tape.filter (· ∈ E)).length : ℚ) / tape.length

theorem share_union {tape : List Ω} {E₁ E₂ : Finset Ω} (h : Disjoint E₁ E₂) :
    share tape (E₁ ∪ E₂) = share tape E₁ + share tape E₂

/-- A coarse reading forgets: read off the same tape, it is the sum of the fine shares (Z3). -/
theorem share_coarse (tape : List Ω) (g : Ω → K) (k : K) :
    share (tape.map g) {k} = ∑ ω ∈ univ.filter (g · = k), share tape {ω}

/-- Zurek's Z3, as counting: the A reading forgets C. -/
theorem z3_from_count {M : ℕ} (tape : List (Fin 2 × Fin M)) (k : Fin 2) :
    share (tape.map Prod.fst) {k} = ∑ j : Fin M, share tape {(k, j)}

/-- Whole periods: N copies of a period have the period's shares. -/
theorem share_periodic (u : List Ω) (N : ℕ) (hN : 0 < N) (E : Finset Ω) :
    share (List.replicate N u).flatten E = share u E

/-- The tower's tape: meetings of two roots on N days (`MeetingsOfTwo.meetAt`, `TickIsThreeClocks.W_pow_30`). -/
def dayTape (a b : Vec8) (N : ℕ) : List ℤ := (List.range (30 * N)).map fun t => pair ((W ^ t) *ᵥ a) b

theorem dayTape_share (a b : Vec8) (N : ℕ) (hN : 0 < N) (E : Finset ℤ) :
    share (dayTape a b N) E = share (dayTape a b 1) E

/-- No periodic count gives an irrational weight. -/
theorem irrational_not_share (x : ℝ) (hx : Irrational x) (tape : List Ω) (E : Finset Ω) :
    ((share tape E : ℚ) : ℝ) ≠ x
```
`share_union`, `share_coarse` are `List.filter`/`countP` lemmas over a disjoint union; `z3_from_count` is
`share_coarse` with `g = Prod.fst`; `share_periodic` is `countP` over `flatten`; `dayTape_share` uses `W_pow_30` to
write `dayTape a b N` as N copies of the day; `irrational_not_share` is `Irrational.ne_rat`.
