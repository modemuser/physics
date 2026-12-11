# Run 1765: the tilt of the boost direction in the complement of E8, exactly (observer's velocity against the links' own time?)

(2 Dec. Folder checked free by `ls`. sympy exact (integers, arithmetic in Q[x]/(Salem polynomial)), mpmath 120 digits, float64 for the all-orders scan. Not Lean. Nothing outside this folder touched; no git, no registry edit. Files: `lib.py`, `run.py` (everything), `results.json`, `run.log`.)

## Searched first
- `registry.py find observer speed angle tilt`: 139 records at half-match; the relevant one is BOT-119 (the observer's angle is literal; 2/9 as the angle between machine and standpoint; open, nothing derived). Nothing on a boost velocity of the Coxeter turn against the links' time.
- `registry.py find Salem plane complement E8 mixes`: CRY-556 (every Salem plane mixes E8 and the complement M), CRY-583 (turns and days are pure boosts), CRY-781 (run 1763: the numbers I am asked to explain: link shares at E12, tilt about 0.15, shares equal for 30 random orders, not explained).
- `seen.py tilt velocity boost direction`: sims/run1763/lab_notes.md and CRY-094 (the SO(1,3) / Doppler lines), CRY-559 (the day is a null rotation). No record gives the tilt in closed form, nor says why the shares are order independent.
- Read CRY-556, CRY-583, CRY-781 in `registry/results/crystal.jsonl`, and sims/run1763/lab_notes.md. Labelling is run 1763's (Lean's): chain 0..n-2, extra node n-1 on node 2, E8 = nodes 0..6 and n-1, node 7 = the E9 node; links n_1 = delta of E9, n_{k+1} = n_k + alpha_{7+k}; q = n-8 links, Gram of the links I - J (n_i.n_i = 0, n_i.n_j = -1), signature (q-1, 1).

## Predictions (made before the computation; the second and third were wrong in part)
P1. The run-1763 'space over time squared' is exactly beta^2 of the new definition (beta = |s|/t); a null vector gives beta = 1. Confirmed.
P2. The complement part c of v+ is fixed by its pairings with the links alone, p_i = v+.n_i (the E8 part pairs to nothing with them); c = sum b_i n_i with b_i = p_i + B, B = sum b. A closed form in Q(lambda) exists because p_i come from the left eigenvector of T, an algebraic vector in Q(lambda). Confirmed (and sharper than I expected, below).
P3. Order independence: 'conjugating the Coxeter element by a simple reflection changes v by that reflection, so the pairings with the links change only by a permutation (reflections in tail roots permute the links) and by nothing for E8 nodes'. WRONG at one node: the reflection in alpha_7 (the E9 node) does not permute the links (alpha_7.n_j = 0, -1, -1, ...), it moves the pairings p_j by f_7 for j >= 2. The shares still come out permuted, but by a different mechanism (proved below: a factor 1/lambda and a cyclic permutation).
P4. The direction of the space part at E12 is generic (not an axis, not a diagonal), with an orbit under the tetrahedral group. Confirmed (8 of the 24).
P5. beta^2 per rung (0.0077) is not exact. Confirmed (it is 0.0076, 0.0078, 0.0077, 0.0073, 0.0068 ..., falling).

## 1. Definition, and how it relates to run 1763
In the complement (form Q(c) = sum b_i^2 - (sum b_i)^2 for c = sum b_i n_i, signature (q-1, 1)) let w = sum n_i (w.w = -q(q-1)) and w_hat = w/sqrt(q(q-1)). For a timelike c split c = t w_hat + s with s.w = 0:
   t^2 = (q-1) B^2/q,  |s|^2 = sum b_i^2 - B^2/q = sum (b_i - B/q)^2,  B = sum b_i,
   beta^2 = |s|^2/t^2 = ( q sum b_i^2 / B^2 - 1 )/(q-1),  beta = |s|/t.
Null check: c = n_1 (b = (1,0,..,0)) gives beta^2 = (q-1)/(q-1) = 1, so light = 1 in the form's own units (verified in results.json `1_null_test` and by the formula). A pure-time vector (all b_i equal) gives 0.
Relation to run 1763: its 'space over time squared' 0.00656, 0.01418, 0.02201, 0.02966 IS beta^2 and its 'tilt |s|/t = 0.081, 0.119, 0.148, 0.172' IS beta (E10..E13): same quantity, now exact. Run 1763's sqrt(0.0220) = 0.148 = beta(E12) = 0.14835562399...
Velocity units at E12: the form is QE = xx - (3/4)T^2 in (T, x) with x = sum b_i sv_i (run 1763's 'light 1/2 cube side' is the walk's form QW, not E12's); E12's null speed is sqrt(3)/2 cube sides a tick (a link has xx = 3/4, T = 1), so beta = |x|/(T sqrt(3)/2); against the walk's light 1/2 the same body goes at sqrt(3) beta. Say which form when quoting.
c-: same beta to all 40 digits for every n (the pairing with v- gives the same shares in the reverse cyclic order), direction: the same multiset of shares, arranged along the reversed cycle (so not the opposite space direction in general, a mirror-permuted one).

## 2. Closed form (hand derivation, then checked exactly)
Derivation (by hand; the three facts used are integer checks in `run.py`, results.json `2_lemma_facts`, E10..E14, E20):
 (a) The E8 nodes (0..6, n-1) and the tail nodes 8..n-2 are not adjacent, and the links are orthogonal to the E8 nodes, so for any word that applies the mirror of node 7 first or last, c_T = s_7 c_hat with c_hat = (Coxeter element of E8) x (Coxeter element of the tail path A_{q-1}). The E8 factor fixes the complement pointwise; the tail factor acts on the links as a q-cycle sigma (s_{7+k} swaps n_k, n_{k+1}: checked exactly).
 (b) P_Gamma alpha_7 = n_1 (alpha_7.n_1 = 0, alpha_7.n_j = -1 for j >= 2, and alpha_7 - n_1 is orthogonal to all links). So P_Gamma(s_7 x) = P_Gamma x - (x.alpha_7) n_1.
 (c) Take the complement part of c_T v = lambda v: lambda c = sigma c - mu n_1 (mu = (c_hat v).alpha_7), hence c = -mu (lambda - sigma)^{-1} n_1 = const * sum_{k=0}^{q-1} lambda^{-k} sigma^k n_1 (sigma^q = 1).
 So THE LINK SHARES ARE A GEOMETRIC PROGRESSION OF RATIO 1/lambda: b_k = lambda^{-k}(1 - 1/lambda)/(1 - lambda^{-q}), k = 0..q-1, laid out along the q-cycle sigma. (Checked: exactly in Q(lambda) for E10..E13, to 1e-117 for E10..E40, and to 1e-13 over all 2^(n-1) Coxeter elements.)
 With r = 1/lambda: sum b^2 = (1-r)(1+r^q)/((1+r)(1-r^q)), hence
   beta^2 = [ q (lambda-1)(lambda^q+1) / ((lambda+1)(lambda^q-1)) - 1 ] / (q-1)
          = [ q tanh(a/2) coth(q a/2) - 1 ] / (q-1),   a = log lambda (the Coxeter rapidity), q = n - 8.
 Check q = 1 gives 0, a -> 0 gives 0. This is PROVED (hand derivation for words with node 7 first/last, plus the flip lemma below for all others; the formula equals the exact eigenvector value as an identity in Q(lambda) for E10..E13: `exact_beta2_equals_closed_form_in_K` true, and to 120 digits for 15 values of n up to 40).
 Limit n -> infinity (q -> infinity, lambda -> plastic number rho, rho^3 = rho + 1): beta^2 -> (rho-1)/(rho+1) = rho^-7 (using rho^4 (rho - 1) = 1), beta_inf = rho^(-7/2) = 0.37373865467209373447... (identity checked to 40 digits). The approach is from below, slowly: E40 0.33460, E160 0.36604, E1000 0.37258, E4000 0.37345.
 Table beta(n) (40 digits in results.json `1_table`; rapidity artanh beta also there):
   E10 0.0810009520742207548    (lambda 1.176281, beta^2 0.0065611542)
   E11 0.1190648714770085078    (1.230391, 0.0141764436)
   E12 0.1483556239905151100    (1.261231, 0.0220093912)
   E13 0.1722190275509461775    (1.280638, 0.0296593935)
   E14 0.1921827520087794596    E15 0.2091595550116829963   E16 0.2237636161553700577
   E17 0.2364367933282646100    E18 0.2475111721897692531   E19 0.2572442799672492773   E20 0.2658406255686180141
   E25 0.2966536184194330179    E30 0.3149785504985416730   E38 0.3317620061520040885   E40 0.3346007962569286315
   rapidity artanh(beta): E10 0.081179, E12 0.149459, E13 0.173953 (all n in results.json).
 Minimal polynomials (exact, characteristic polynomial of multiplication by beta^2 in Q[x]/(Salem), irreducible in every case; beta^2 lies in the real subfield Q(lambda + 1/lambda), degree 5, 5, 5, 4):
   E10: Y^5 + 43 Y^4 + 314 Y^3 + 518 Y^2 + 149 Y - 1
   E11: Y^5 - 14 Y^4 + 10 Y^3 + 179 Y^2 + 68 Y - 1
   E12: 243 Y^5 + 6561 Y^4 + 47358 Y^3 + 60354 Y^2 + 16959 Y - 403
   E13: 16 Y^4 - 264 Y^3 + 596 Y^2 + 286 Y - 9
 For beta itself substitute Y = Z^2: still irreducible (degree 10, 10, 10, 8), so beta is not in Q(lambda): sqrt is a genuine extra quadratic step.
 beta^2 per rung (E11-E10 ... E20-E19): 0.00762, 0.00783, 0.00765, 0.00727, 0.00681, 0.00632, 0.00583, 0.00536, 0.00491, 0.00450: not constant, not exact.

## 3. Why the shares do not depend on the order (PROVED in outline, observed completely)
Facts: all Coxeter elements of a tree are the 2^(n-1) acyclic orientations of its edges, any two joined by source-to-sink flips c -> s_i c s_i (standard theorem; I did not re-prove it). The eigenvector of the flipped element is s_i v. The complement part transforms as:
 - i an E8 node (0..6, n-1): s_i fixes the links, complement part unchanged (shares identical, same assignment).
 - i a tail node (8..n-2): s_i is a transposition of two links; shares permuted, scale unchanged.
 - i = 7 (E9 node): c_Gamma(new) = lambda^{-1} sigma c_Gamma(old) (from c = s_7 c_hat, v_new = s_7 v = lambda^{-1} c_hat v and c_hat acting on the complement as the q-cycle sigma). So the scale changes by 1/lambda and the links are cyclically permuted: shares as a multiset unchanged. Checked at E12 in 60 digits: ratio of the B's (scale) = lambda to 30 digits, sorted shares equal.
 Hence beta (scale free) and the multiset of shares are the same for every Coxeter element. My prediction P3 had missed the node-7 case; the reason in my first idea (pairing with extra roots conjugation invariant) holds for all nodes except 7, and 7 is where the E8 split is not preserved.
 Wider test (numerical, float64): ALL 2^(n-1) orientations at E10 (512), E11 (1024), E12 (2048), E13 (4096), words with every interleaving of E8 and extra nodes included: sorted shares agree to 1e-14; and shares are a geometric progression of ratio 1/lambda in every one (dev 1e-14); 300 random shuffled words at E14 and E15: same (1e-13). So invariant, not nearly so.
 Which link gets which share depends ONLY on the orientation of the q-1 edges of the path 7-8-...-(n-2) (E10..E13: 2, 4, 8, 16 distinct assignments = 2^(q-1), each orientation of those edges giving exactly one; the orientations of all other edges change nothing). The rule (observed in all cases, E11, E12, E13): write bit_j = 1 if in the word the mirror of the HIGHER node of the edge (6+j, 7+j) acts first (j = 1..q-1; link 0-based labels 0..q-1 = n_1..n_q). Then links in decreasing share are: the links j < q-1 with bit_{j+1} = 1 in increasing j, then link q-1, then the links with bit 0 in decreasing j (a unimodal arrangement). Example E12: bits (1,1,1) -> links 0,1,2,3 (n_1 the largest); (0,0,0) -> 3,2,1,0; the bipartite word -> link order n_1 > n_3 > n_4 > n_2, i.e. (0.3425, 0.2715, 0.2153, 0.1707) for n_1, n_3, n_4, n_2.
 Limit: the rule is observed, not proved (the flips prove the multiset; the exact arrangement per orientation is read from 2^(q-1) cases for q <= 5).

## 4. The direction in space at E12 (tower convention: x = sum b_i sv_i, sv_i = (+++), (+--), (-+-), (--+) over 2, sum b = 1)
For the shares (1, r, r^2, r^3)/(1+r+r^2+r^3) laid on the four links in some order, the cube-axis components of x are the three pair-splittings (links 1,2 against 3,4 and the like). In rank order (largest share first) they are, up to signs and the order of the axes,
   x proportional to ( (1+r)^2, 1+r^2, 1-r^2 ),   r = 1/lambda_12 = 0.792876...
(unit vector 0.88733, 0.44959, 0.10251; |x|^2 = 0.016507 = sum b^2 - 1/4, checked). The three entries never coincide or vanish for 0 < r < 1 (sympy: all four equations have no solution there). So s is GENERIC: not along a cube axis (27.46 degrees off the nearest axis), not a body diagonal (33.79 degrees off), not a face diagonal (19.03 degrees off). The 8 orientations of the path give 8 space vectors of equal length, all in one orbit of the tetrahedral group T_d (24 images; 8 of them occur), 4 of them proper rotations of the first and 4 mirror images: both hands occur, the Coxeter word chooses. (Components in the cube axes for the bipartite word: x = (0.01317, 0.11400, 0.05776) up to sign pattern, matching run 1763's shares.)
Not shown: that the direction has any link to a physical direction; it is a direction relative to the cube of the four links only.

## 5. Guide-level numbers (a GUIDE, nothing derived; no comparison with measurement meant)
beta(E12) = 0.148356, beta(E13) = 0.172219; beta^2(E12) = 0.022009, beta^2(E13) = 0.029659.
 - against k/137.036: beta*137.036 = 20.33 (E12), 23.60 (E13): not near integers; beta^2*137.036 = 3.016 (E12: miss 0.53 percent against 3), 4.064 (E13: miss 1.6 percent against 4). One near miss out of four, at the half-percent level, with k free: it is a coincidence-level match, and E13 does not follow it. Not kept as a lead beyond this.
 - against 2/9 (0.2222) and (2/9)^2 (0.04938): beta/(2/9) = 0.668 (E12), 0.775 (E13); beta^2/(2/9)^2 = 0.446, 0.601; nothing. Against sin(2/9) = 0.2204 and tan(2/9) = 0.2260 (2/9 read as radians): ratios 0.673, 0.657 (E12). With 2/9 of a turn: beta/sin(2 pi 2/9) = 0.1506 (E12): no match.
 - against lambda^-k: log(beta)/log(1/lambda) = 8.22 (E12), 7.11 (E13): not an integer. 
 - The closed form shows why such matches should not be expected: beta^2 is a rational function of lambda and of q = n-8; beta_inf^2 = rho^-7.
 - 'Differences per rung about 0.0077': not exact (0.00762, 0.00783, 0.00765, 0.00727, ...). It is a smooth function of q and lambda that is nearly linear for the first rungs.
 Observation only (a guide, not a result): rho^-7 = (rho-1)/(rho+1) = tanh(log(rho)/2) = 0.13968, a number from the plastic number alone; beta_inf = 0.37374.

## What this supports and what not
Supports: the tilt of the boost axis against the links' own time is a definite, order-independent number, beta_n = sqrt( [q tanh(a/2) coth(q a/2) - 1]/(q-1) ) with a = log lambda, rising from 0.081 (E10) to 0.3737 (E-infinity) with no peak at E12. As a reading, 'the observer's speed through the tower's time' is a way to say this, but the computation does not tell which observer: the tilt is a property of the Coxeter turn T, v+ and the split E8 + complement, with the links' time w singled out only by the symmetric Gram I - J. Not shown: that w is the observer's rest frame; that the observer is at rest in the E8 sense; any link of the angle (hand) to the three-dimensional space. The beta values come from the complement's own form only.
Open/limits: (1) the arrangement rule of the shares over the path orientations is observed for q = 2..5 (E10..E13), not proved; (2) the source-sink connectivity theorem is cited, not re-proved; (3) the hand-derivation of (a) to (c) is checked by integer facts and by exact equality for E10..E13, not Lean; (4) E8 split is the one used in run 1763 (nodes 0..6 and n-1); for a different embedding of E8 (e.g. E8 at the other end of the tree) the formula was not computed; (5) the numerical scans are float64 (1e-14).
Slips: none in the numbers; my first explanation of the order independence missed the node-7 flip (see P3).
