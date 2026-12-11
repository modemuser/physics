# run 1680: the coordinator's candidate for Koide's circulant, tested joint by joint

Exploration; every finding is a lead. Koide's numbers (Q = 2/3, delta = 2/9, mu/e = 206.77, tau/mu = 16.818, m_e, m_mu, m_tau) are a GUIDE from
measurement (CRY-635), never a result, never fitted here. Code: `run.py` (all exact/numeric identities; writes `results.json`),
`rederive_roots.py` (copy of run1673/a.py writing into this folder: re-derives the root-level facts; log `rederive_roots.log`).
Run: `cd <local-path>; .venv/bin/python sims/run1680/run.py`.

## Searched first
`registry.py find` and `seen.py`: "complex time", "event of two sum difference", "wheel overlaps", "Koide", "angle per tick",
"observer reads the root", "keeps the squares". Nothing named Koide circulant outside CRY-635, 644, 647, 648, 654. Read in full (printed from the
jsonl): BOT-008, 009, 119, 125, 126, 339, 343, CRY-548, 552, 555, 560, 217, 244, 253, 635, 644, 647, 648, 654, MAT-112 (the tower's pointer
to the wheel); notes/tower-wrap-2026-11-26.md; notes/tower-code/two-e8s-from-the-chats.md (lines 73 to 84); tower code runs 631, 635, 638,
639, 705, 730, 746; lab notes of run1674 (code and results of 1673, 1678 read in part).

## Task 1: what the TOWER's own wheel is (faithful summary)
(files: notes/tower-wrap-2026-11-26.md lines 5-7, 11-13, 29-34, 50-56; notes/tower-code/two-e8s-from-the-chats.md lines 73-84;
notes/tower-code/runs/run638.py, run639.py, run730.py, run746.py; registry MAT-112, BOT-119, BOT-125.)
- WHAT IT IS: a FORMULA, not a matrix. The tower's wheel is m_k proportional to (1 + sqrt2 cos(delta + 2 pi k/3))^2, the three charged leptons
  on Brannen's form. It was found 7 Nov (chats, E MSG 3759-3762) by fitting the measured masses ("a phase of 2/9, which nobody can explain"; the phase in RADIANS: "2/9 of a radian, not of a full turn"). Runs 631-641, 644, 701-710, 714,
  728-730, 745-746. Run 638 is the fit; 705 a search over slab products for the ratios (misses by 5 per cent); 730 compares the wheel at
  delta = 2/9 (background) with delta = sqrt(2/9) (observer): charged leptons need 2/9. MAT-112 records it as a lead, PARKED: "a sandbox finding of
  the tower, not redone on the map ... a fit to measured values ... the wiring that locks the wheel not yet built; the share-to-radians step open".
- The tower's own readings of the parts (all readings, no proof): 120 degrees (2 pi k/3) = the colour triangle, and in the written paragraph
  "the observer's own clock counted in whole ticks: k of 3 turns, the overlaps 2, -1, -1 in ninths (run 746)"; sqrt2 = "the diagonal of two
  unit latches" (Pythagoras, as in the candidate, but a remark: no operator); 2/9 = p(1-p) = det alpha-omega of a three-ring node "counted twice
  over" (run 639: a ring with 2 on, 1 off), also det chi (run 729) "a count of tick pairs", which the background reads, while the observer
  reads its root sqrt(2/9) (this is the tower's "observer reads the root"); and the paragraph "Turns and radians": the length 2/9 laid on
  the observer's circle with radius one is 2/9 radian (arc/radius), "tau = 2 pi is not a free factor".
- Run 746 (the "overlaps"): x = [1,0,0] (NOR face of a period-3 cycle on 1 of 3), covariance at lag k of the pattern with itself minus p^2: lags 0,1,2 give
  (2, -1, -1)/9 = (2/9) cos(2 pi k/3). That is the lag-covariance of ONE token on a ring of three: a real symmetric circulant a = 2/9,
  b = -1/9, which I compute below is (1/3)(1 - J/3), eigenvalues (0, 1/3, 1/3). It gives the POSITIONS cos(2 pi k/3) with 2/9 as the AMPLITUDE
  of the cosine; in Brannen's formula 2/9 is the SHIFT inside the cosine. The tower never connects the two roles of 2/9. (my reading)
- WHAT IT CONTAINS of the candidate: the three positions 2 pi k/3 (a cyclic Z3, = P's eigenphases, in the tower the colour triangle / the clock of
  3); sqrt2 as a diagonal of unit steps (Pythagoras, as a word); 2/9 in radians as a count wrapped on a circle (the BOT-126 reading, its source);
  the square (mass = amplitude squared; "the observer reads the root"). WHAT IT LACKS: any matrix, any operator M, any "stay = 1" term,
  any event of two, any forward/backward pair e^{+-i delta}, any reason for 1/sqrt2 other than the word "diagonal of two unit latches", and the wiring
  ("not yet built"). Quarks do not sit on the wheel (tower run 644). So the tower does NOT already contain M as an operator; it contains the
  eigenvalue formula, with the same parts as readings.
- Status here: MAT-112 lead/parked; CRY-635 and CRY-648 use it as a guide.

## Predictions (before any probe; items marked * were seen by hand while planning, before running anything)
P1. E_plus = (X+Y)/sqrt2 with X = e^{i d}P, Y = X^dagger = e^{-i d}P^{-1}: Hermitian circulant, eigenvalues sqrt2 cos(d + 2 pi n/3); E_minus anti-Hermitian
    with eigenvalues i sqrt2 sin(d + 2 pi n/3); E_plus^2 - E_minus^2 = 2 (Pythagoras for operators: one phasor e^{i theta_n}, sum output = real part,
    difference output = i times the imaginary part).
P2*. E_plus(d + pi/2) = i E_minus(d): the difference output is the sum output with the phase turned by a quarter: so CRY-648's skew coupling
    c(P - P^-1) is E_minus at d = 0, equally E_plus at d = pi/2 (an identity of operators; the Hermitian form iY of CRY-648).
P3*. A STRONGER reading than the coordinator's: take the event of two on a pair of COPIES (wires = copy n and n+1), H_d = (1/sqrt2)[[1, e^{-id}],[e^{id}, -1]]
    (a Hermitian involution: done twice gives back what went in) and let the three pairs (1,2), (2,3), (3,1) of the triangle meet, summed:
    sum of H_d over the pairs = 1 + (e^{id}P + e^{-id}P^-1)/sqrt2 = M EXACTLY: the "1" is the copy NOT in the pair (identity on the untouched wire) plus the two
    diagonal sign terms +-1/sqrt2 which cancel around the cycle; no stay put in. The phase d is a flux 3d through the triangle (not gaugeable).
P4*. With only E8's skew hop Y = P - P^-1 and its powers (Y^3 = -3Y, so the algebra is {1, Y, Y^2} = all circulants): without the identity, h1 iY + h2 Y^2 has a = -2 h2,
    b = h2 + i h1: r = |b|/|a| = 1/sqrt2 needs |h1| = |h2|, and then the phase is +-pi/12 mod 2 pi/3 (NOT pi/4: the coordinator's pi/4 forgot that a < 0 shifts the
    effective phase by pi): the EDGE of the positivity window, lightest mass exactly 0, masses ratio sqrt: 2 + sqrt3. 2/9 is not reachable. Always a zero mode on the
    constant vector (any element without the identity kills it).
P5. Root level: the neutral colourless sums are 8 of 520, all same-copy (re-derived by rederive_roots.py): no symmetric different-copy neutral hop.
P6. delta = 2/9 per tick only; per frame of 30 it is 20/3 rad, outside the window (by hand); E8's own tick phase is 2 pi/30 = 0.2094 (T_8 has
    eigenphases m/30), inside the window and 6 per cent from 2/9: a structural candidate, not 2/9.
P7. The framework's mass is linear in the singular value sigma of the crossing (CRY-644: cos w = cos(m sigma) cos phi): Brannen's squares need the crossing to be M^2 (or M M^dagger),
    not M. M^2 = 3 + (cross terms of different events) with each H^2 = 1.
P8. The body's turn S_theta of CRY-555 (time projector J/3, space 1 - J/3) is S_3-symmetric (commutes with all family permutations); P and P^-1 are not: no exact map of the
    forward/backward phases onto the time/space phases; but M(d=0) = (1+sqrt2) P_t + (1 - 1/sqrt2) P_s: the delta = 0 circulant IS a time part plus a space part, and delta splits
    the space part into two: delta != 0 is the hand (BOT-339).

## Results (run.py, sympy exact unless "numeric"; results.json)
### Task 2: the event of two on the two steps (R1, the coordinator's reading)
X = e^{id}P, Y = e^{-id}P^-1 = X^dagger, XY = 1. E+ = (X+Y)/sqrt2 (Hermitian circulant, b = e^{id}/sqrt2), E- = (X-Y)/sqrt2 (anti-Hermitian). Proven by sympy:
- E+ E+^H + E- E-^H = XX^H + YY^H = 2*1, equivalently E+^2 - E-^2 = 2: Pythagoras for operators (BOT-009's x^2 + y^2 kept, on operators). On the mode n: X_n = e^{i theta_n}, theta_n = d + 2 pi n/3:
  E+ = sqrt2 cos theta_n, E- = i sqrt2 sin theta_n: sum output = real part, difference output = i x imaginary part of ONE phasor; charpoly(E+) = lam^3 - (3/2) lam - cos(3d)/sqrt2.
- M = 1 + E+ has eigenvalues 1 + sqrt2 cos(d + 2 pi n/3) (max numeric error 1.3e-15): Brannen's form EXACTLY. Koide's modulus 1/sqrt2 is the event of two's normalisation:
  a^2 = |b|^2 + |b-bar|^2 reads "stay (1) has the weight of the diagonal of the two steps (sqrt(1/2+1/2))", but the "1" is NOT produced by the event: R1 puts it in (a NAMING).
- E+(d + pi/2) = i E-(d) (exact): the difference output is the sum output with the phase turned a quarter. E-(0) = (P - P^-1)/sqrt2 = CRY-648's Y/(c sqrt2); and the Hermitian form iY of CRY-648 is the sum
  output at d = pi/2 ((a, delta) = (0, pi/2)). Same operator up to scale: E8 holds E-(0), equivalently E+(pi/2).
  BUT: E8's coupling on a pair of copies is the real quarter-rotation [[0,1],[-1,0]] (square = -1, shares 0 and 1), not an event of two (an involution with every share 1/2, BOT-008). So the
  identification E8 = "the difference output" holds only in the R1 sense (wires = forward step and back step); on pairs of copies E8's hop is a different operator.
### R2 (my reading, a stronger one): the event of two on a pair of COPIES, the three pairs of the triangle summed
H_d on wires (n, n+1) = (1/sqrt2)[[1, e^{-id}],[e^{id}, -1]] (identity on the third copy) = (cos d sx + sin d sy + sz)/sqrt2 on the pair: a Hermitian involution, H^2 = 1 ("an event done twice gives back what went in", proven), an axis tilted
45 degrees from z (equal weight of diagonal and in-plane part: the event's half shares) with azimuth d. Proven exactly: H_{12} + H_{23} + H_{31} = 1 + (e^{id}P + e^{-id}P^-1)/sqrt2 = M. The "1" is the identity on the copy NOT in the pair
plus the diagonal terms +1/sqrt2 and -1/sqrt2 that cancel around the cycle (consistent orientation, either sign; with mixed orientation the diagonal is (1+sqrt2, 1, 1-sqrt2): the cancellation needs one fixed order
around the triangle, BOT-339's fixed order). Nothing is put in but "all three pairs meet, summed". The sum sends sum-output AND difference-output of every pair into the matrix: both outputs of the event are present, the sum output as the hop
(+1/sqrt2 each way), the difference output giving the -1/sqrt2 diagonal that cancels. The phase: with random phases phi_n on the three links the spectrum depends ONLY on the flux phi_1+phi_2+phi_3 = 3d (verified, error 9e-16): d is a flux through the triangle,
not a gauge choice. 3d = 2/3 when d = 2/9 (= omega, share of bits: a coincidence in counts, a lead only, 3 * alpha omega = omega because alpha = 1/3).
M(d=0) = (1+sqrt2) P_t + (1 - 1/sqrt2) P_s, P_t = J/3: the d = 0 circulant is a time part and a space part (the body's turn of CRY-555 splits the same way).
### Root level and second order: is the symmetric different-copy hop in the framework?
- Root level, re-derived (rederive_roots.py, a copy of run1673/a.py): on M+ the orthogonality graph (e1.e2 = 0, different links fuse) has 2240 ordered pairs, 520 distinct sums e1+e2 of norm 4, only 8 neutral and colourless,
  and all 64 neutral pairs are SAME-copy (Dirac mates); 0 between different copies (neutral graph N0: diagonal blocks 16 each, spectrum +-1 x 32). The off-diagonal (v_a+v_b) sums are the D5 three-form with an A3 weight: coloured/charged, no
  neutral component. So at root level the symmetric hop between DIFFERENT copies is ABSENT for a neutral colourless vacuum: it does not exist as a root; E12 gives only the same-copy symmetric piece. Re-confirmed, not new (CRY-647).
- Second order (an event done twice): Y = P - P^-1 has Y^2 = P + P^-1 - 2 and Y^3 = -3Y, so {1, Y, Y^2} spans ALL circulants: the square of the skew hop IS a symmetric different-copy hop WITH a diagonal -2 (run 1674's meeting operator
  Y Y^T: a = 2, b = -1). With H = h0 + h1 iY + h2 Y^2: a = h0 - 2 h2, b = h2 + i h1. With h0 = 0 (no independent same-copy term): the constant vector is a zero mode always (the lightest mass is zero), and
  r = |b|/|a| = sqrt(h1^2+h2^2)/(2|h2|) >= 1/2; Koide's r = 1/sqrt2 needs |h1| = |h2|. The coordinator's pi/4 is the RAW arg b, but a = -2 h2 < 0 shifts the phase by pi:
  the effective phase is +-pi/12 mod 2 pi/3 (computed: delta_eff = -+0.2618): EXACTLY the edge of the positivity window, the lightest sqrt-mass exactly 0, eigenvalues (0, -1.268, -4.732), ratio 2 + sqrt3 = 3.732, Q = 2/3 holds.
  So the family reachable from E8's skew hop, its square and NO independent identity contains Koide's modulus only at delta = +-pi/12 (a massless state), never at 2/9. 2/9 needs an independent h0 (CRY-647's same-copy term) and then the (r, delta) are three free numbers.
  A lead (not a result): pi/12 = 2 pi/24 is one step of the turn of 24 (CRY-217), and Brannen's neutrino phase is 2/9 + pi/12 in the tower note (not examined).
### Task 3: the phase
- The day is NOT a phase: CRY-552's T_9^30 has all eigenvalues 1 (orders 1,1,2,3,5 all divide 30): a unipotent Eichler shear x -> x - (x.b) delta, a translation along the null arrow by an amount linear in the state; it carries no angle. The spiral (phases)
  is T_8 with eigenphases 2 pi m/30, m in {1,7,11,13,17,19,23,29}; reduced mod 2 pi/3 (what the circulant sees) these are +-2 pi/30 = +-0.2094 and +-pi/5 = +-0.6283. So the tick's phase of E8 itself is 2 pi/30 = 0.2094, which is 6.1 per cent
  from 2/9 and inside the window; a candidate that needs no radians-from-shares step (it is a full turn / 30, the Coxeter number): at delta = 2 pi/30 the ratios (guide) are mu/e = 109.9, tau/mu = 17.92: not the measured 206.77, 16.82. So the two candidates differ.
- Frames: one frame per family step does not give 2/9: 30 ticks x 2/9 = 20/3 rad = 0.3835 mod 2 pi (outside the window, a negative eigenvalue, Q(moduli) = 0.576); day of 24: -0.950; 8 ticks per family step (P = (turn of 24)^8): 16/9 = 1.778 -> -0.316 (outside);
  1/3 tick: 2/27 = 0.074 (mu/e = 3.6); 3 ticks (a loop of 3 steps): flux 2/3. ONLY "one tick per family step" gives 2/9 (confirms run 1674's prediction 5); the circulant sees only 3d mod 2 pi, i.e. the flux around the triangle,
  not d: flux = three ticks of angle 2/9 each. A frame is an n_1 shift (run 1678), a translation, not an angle.
- Readings of 2/9 without ticks: p(1-p) for one family of three (uniform) = 1/3 * 2/3 = 2/9 is an exact number of the three-ness; but the row of M has probabilities (1/2, 1/4, 1/4) (stay, hop, hop), not thirds, and the tower's overlaps (run 746) carry 2/9 as the
  AMPLITUDE of cos(2 pi k/3), (1/3)(1 - J/3) with eigenvalues (0, 1/3, 1/3) (verified), not as a shift. The two roles of 2/9 (amplitude of the lag-covariance, shift in Brannen) are not connected by anything I found. No reading found that makes 2/9 a consequence;
  the only exact link is BOT-126's adopted "one tick per step, radians" (and BOT-343 for counts).
- Opposite phases and the body's turn: S_theta = e^{-i th} P_t - e^{i th} P_s (CRY-555) commutes with every permutation of the three copies (proven, sympy); P and M(delta != 0) do not (M commutes with the transposition (12) at delta = 0 only).
  So no exact map of "forward step e^{id}P, back step e^{-id}P^-1" onto "time part e^{-ith}, space part -e^{ith}"; they are different splittings (modes {0} | {1,2} for the turn, direction of the cycle for P). What is exact: M(0) = (1+sqrt2) P_t + (1-1/sqrt2) P_s, and a phase d != 0 is what splits P_s into the two
  modes n = 1, 2: delta != 0 is the HAND (BOT-339, the fixed order). A lead of shape, not a map.
### Task 4: the square
- The framework's mass is linear in the singular value of the crossing (CRY-644: cos w = cos(m sigma) cos phi). With the crossing = M the masses would be |lambda_n| (linear), at d = 2/9: Q = 0.478 and ratios 14.4, 4.1 (guide: nowhere near the measured). Brannen's squares need the crossing to be M^2 = M M^dagger
  (the round trip L -> R -> L), whose singular values are lambda_n^2 (then Q = 2/3 for any d). The tower says the same in words: mass = (amplitude)^2, "the observer reads the root" (tower-wrap sec. 2, BOT-125 third item): the background's count is lambda^2, the observer's amplitude is lambda.
  This is a NAMING of which operator is the crossing; the records' law does not force it.
- M^2 = 2 + (sqrt2 e^{id} + e^{-2id}/2) P + h.c. (proven): at d = 2/9: |b| = 1.8334, arg b = 0.0528, |b|/a = 0.9167: not 1/sqrt2, phase not 2/9: M^2 is not itself of the Koide form (as expected; its eigenvalues are the masses). And M^2 = 3*1 + sum over ordered pairs i != j of H_i H_j (proven): each event done twice gives back 1 (three times), the rest are products of two different events
  (the thirds in two orders). So "the meeting done twice" contains the event's own undoing, 3*1, plus the cross terms (in which BOT-339's fixed order would single out half).
### Task 5: numbers (GUIDE, measured m_e, m_mu, m_tau typed from memory; measured mu/e = 206.768, tau/mu = 16.817)
delta = 2/9: mu/e = 206.770, tau/mu = 16.818 (guide match, as known). 2 pi/30: 109.9, 17.92. pi/12: lightest mass 0, tau/mu = 13.93 (= (2+sqrt3)^2... check: the sqrt ratio 3.732, squared 13.93). 2/27: 3.56, 39.1. 0: 1.0, 67.9. 0.2222248 (the guide fit): 206.80, 16.8178.
Other phases from the table (16/9, 20/3, 16/3, 2/3, pi/4) leave the window: a negative eigenvalue, Q(moduli) between 0.41 and 0.62.
## Task 6: summary table (verdicts)
| joint | verdict | object |
|---|---|---|
| cyclic P on three copies | STRUCTURE | CRY-217/648: Coxeter element of the A2 on nodes 7, 8; P^3 = 1 |
| event of two on the pair (n, n+1) as Hermitian involution, shares 1/2, axis 45 degrees | STRUCTURE (identity) | BOT-008 + sympy: H^2 = 1, H = (cos d sx + sin d sy + sz)/sqrt2 |
| "stay = 1" | R1: A NAMING (put in). R2: STRUCTURE as an identity (the untouched copy plus cancelling diagonal signs, needs a fixed orientation) | sum of the three pair events = M |
| 1/sqrt2 off-diagonal | STRUCTURE inside the event (the half share of each event); the ratio stay : hop = 1 : 1/sqrt2 comes with R2 only | BOT-008/009 |
| existence of the sum output | STRUCTURE (an event of two always has both outputs; the sum output is the hop); BUT at root level the neutral different-copy symmetric hop is ABSENT (8 of 520 neutral sums, all same-copy); at second order the symmetric hop = Y^2 exists but with a = -2 h2 and Koide modulus only at delta = +-pi/12 (zero mass) | CRY-647, this run |
| E8's skew coupling is the difference output | A NAMING (only in R1, as E-(0) = E+(pi/2) up to scale; on pairs of copies E8's hop is a quarter rotation, not an event of two) | CRY-648 |
| opposite phases on forward and back | STRUCTURE (X^H = Y, Hermiticity) but the phase itself is a FLUX 3d through the triangle, not gaugeable | gauge test |
| 2/9 value | FAILS to be a consequence: only "one tick per family step x BOT-126" gives it (adopted, not derived); a frame or a day does not (0.3835, -0.95); the E8 tick phase 2 pi/30 is a different number (6 per cent off) | CRY-552, BOT-126 |
| complex time as phase | FAILS as stated: the day T_9^30 is unipotent (a shear, eigenvalues all 1); phases live only in T_8 (spiral) | CRY-552 |
| one frame per family step | A NAMING (a frame is an n_1 shift, a translation; copies differ by one frame, CRY-244/253) | |
| body's turn S_theta ~ family steps | A NAMING at best (different splittings); the exact thing is M(0) = time + space part and delta = the hand | CRY-555 |
| the square | A NAMING: framework masses are linear in sigma; M^2 as the crossing is put in; the tower has the square in words | CRY-644, tower |
## Failed or corrected predictions, slips, limits
- The coordinator's pi/4 (route: skew + square with modulus 1/sqrt2): wrong by the sign of a; effective phase is +-pi/12 (the edge). (My P4 had it.)
- Plan said "E+^2 + (iE-)^2 = ?": the exact form is E+^2 - E-^2 = 2 (E- anti-Hermitian). My label "commutators ... zero?" in run.py came out False: the cyclic sum of commutators [H_i,H_j] does not vanish, as the ordered product is not symmetric (hand);
  it does not enter M or M^2. The line "M(delta) commutes with (12) only at ..." label is clumsy: M commutes with (12) at delta = 0 (True) and not at 2/9 (False).
- Not done: Lean; the S4 signs of the Lie lift; the actual E12 construction of the symmetric hop; whether the sum over three pairs is the physical meeting (versus the ordered product of run 1674, which is not circulant); no potential; the wrap
  from share to radians remains BOT-126's adoption. All numbers against measurement are a guide, typed from memory.
- Sharpest next computation: build the three pair-events as actual E12/E8 meetings (reflections of the three roots of the A2 on nodes 7, 8: the three transpositions (12), (23), (13) are exactly the pair events' permutation parts) and ask if the meeting
  operator is the SUM over the A2's positive roots of (swap + diagonal sign)/sqrt2 with the sign diagonal cancelling: i.e. test M = (1/sqrt2) sum_{alpha in Phi+(A2)} s_alpha + (1 - 1/sqrt2) 1, which at delta=0 holds (J/sqrt2 + (1-1/sqrt2) 1) and needs a Z3 flux only for delta.
