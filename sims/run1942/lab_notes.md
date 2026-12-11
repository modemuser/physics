# Run 1942: is a chi and its opposite a pair? (the blank 'which two things are the pair')

new: the joint record of a chi and its opposite over a day as a three-outcome distribution (empty together; +,-; -,+), its Shannon entropy and Schmidt rank by class of counts; classical CHSH over tick-shifts for every class; comparison with the quantum value 2 sqrt(1 + 4 alpha omega).
reproduced: the classes of counts (CRY-1509: 2, 6, 60, 52, 60, 50, 10 roots), the bits g_t = <W^t a, theta> (physics.tick), R(s) autocorrelation of CRY-1556 (checked numerically against the closed form in the script), Bell's local bound 2 and Tsirelson 2 sqrt2 (CRY-097/735/740).

## Searched first
`registry.py find Bell CHSH pair state` (CRY-097, 100, 650, 735, 740, 875 all Bell on the light pair / helicity pair, not on chi and -chi); `find Schmidt opposite` (BOT-084 'chi as a pair of opposite links' is a different object: two links of one place); `seen.py opposite root pair Schmidt`. No earlier record takes chi and -chi as the two parties or tabulates Schmidt weights from the dots. BLANKS.md 'the coil and the pair' names the blank.

## Tested
1. Classical: C(a,b) = (1/30) sum_t g_{t+a}(chi) g_{t+b}(-chi) = -R(a-b). CHSH over all 30^4 shifts (by differences) in three normalisations: (N1) outcomes g/gmax (a genuine +-1/0 local model, Bell bound must hold), (N2) E = C/R(0) (a correlation coefficient: not a Bell test, may exceed 2), and the sign-only outcome sgn(g).
2. Quantum pair with the class's shares: S = 2 sqrt(1 + 4 alpha omega).
3. Joint record of (chi, -chi): P(0,0)=alpha, P(+,-), P(-,+) (size-two bits: levels +-1,+-2 counted separately, so more outcomes). Pure state with amplitudes sqrt P: Shannon entropy, Schmidt rank. CHSH lower bound from the two largest Schmidt weights (renormalised), stated as a lower bound.
4. Ring phases c_2, c_3, c_5 of the autocorrelation as candidates for x - y: listed, no claim.
5. Other pairs: (i) root and C4 image, (ii) weak-doublet members (same tick's-frame colour and Y, opposite T3, inner product 1), (iii) chi and itself a day apart (same sequence), (iv) chi and theta (the reader): dots <W^t a, theta> are the meeting sequence.

## Predicted (before running)
P1. g_t(-chi) = -g_t(chi) exactly, so the joint record is perfectly correlated in 'empty or not' (support identical): yes.
P2. N1 classical S_max <= 2 for every class (a theorem for fixed sequences with |A| <= 1); reached exactly (= 2) only for the class(es) where the dots are +-1 on every tick (W: alpha = 0) and perhaps others by luck of the ring phases; classes with many empty ticks (e^c, alpha = 4/5) stay well below 2 (guess about 0.5 to 1 after the omega normalisation of N1).
P3. N2 (normalised by R(0)) may exceed 2 for some classes (it is a correlation coefficient of real vectors, bound 2 sqrt2): I expect it exceeds 2 for at least the lepton doublet class and not for W.
P4. Quantum values: W 2, gluon 2.749, doublet 2.828, e^c 2.561; classical < quantum except W (equal 2 = 2).
P5. Schmidt rank 3 for classes with both signs of dot, 2 for the (24,6) class only if all its dots have one sign (straight movers), else 3 or more. Entropy of (alpha, p+, p-) between ln2 and ln3, by class.
P6. The pair (chi, -chi) as a quantum pair with Schmidt weights alpha, p+, p- is a lower bound 2 sqrt(1+4 a1 a2) with the two largest weights: it is >= 2 for every class and exceeds 2 sqrt2 never.

## Results (run.py, 28 s; full output in results.txt)
P1 holds exactly: g(-r) = -g(r) on all 240 roots, identical support. The joint record of (chi, -chi) is perfectly correlated in 'empty or not' and anti-correlated in sign.

| class (E,Q) | roots | classical S_max, outcomes g/gmax (N1) | E=C/R(0) (N2, not a Bell test) | quantum 2 sqrt(1+4 alpha omega) | joint-record entropy (nats) | Schmidt rank | Schmidt-bound S (two largest weights) |
|---|---|---|---|---|---|---|---|
| (0,30) W | 2 | 2.0000 | 2.0000 | 2.0000 | ln2 = 0.6931 | 2 (weights 1/2,1/2 on (+,-),(-,+)) | 2.8284 |
| (10,20) gluon | 6 | 1.6667 | 2.5000 | 2.7487 | ln3 = 1.0986 | 3 | 2.8284 |
| (14,16) quark Q | 60 | 0.3333 | 2.1053 | 2.8253 | 1.1611 | 4 (one dot of size 2) | 2.7753 |
| (15,15) doublet | 52 | 1.0000 | 2.0000 | 2.8284 | 1.011..1.030 | 3 | 2.784..2.800 |
| (16,14) | 60 | 1.0667 | 2.2857 | 2.8253 | 1.0096 | 3 | 2.7487 |
| (18,12) | 50 | 0.8000 | 2.0000 | 2.8000 | 0.928..0.950 | 3 | 2.646..2.722 |
| (24,6) e^c | 10 | 0.2000 | 1.0000 | 2.5612 | 0.5004 = Shannon(4/5,1/5) | 2 (single sign, straight mover) | 2.5612 |

N1 <= 2 for every root (and for sgn outcomes): confirmed; equality only for W (dots +-1 every tick, R(s) = (-1)^s). The 4-shift optimum is a small number: classes sit far under 2 (e^c 0.2 = its omega; Q 1/3).
Ring phases (item 4): -chi has every ring coefficient c_k multiplied by -1, i.e. all ring phases shifted by pi at once (period 2, 3 and 5). The absolute phases of c_2, c_3, c_5 depend on the tick origin (shift s multiplies c_k by e^{2 pi i k s/30}); per class they are multiples of pi/15. x - y = pi is the one value the opposite pair gives, equal on all rings; nothing selects x and y separately. No claim.
Other pairs (N1 classical, max over pairs): (i) root and C4 image: 1.067 (mean 0.56; (i2) C4^2 image reaches 2.0 only for the two W, mean 0.66); (ii) weak-doublet members (56 pairs, Q and L doublets): max 1.0; (iii) chi with itself a day apart: identical to item 1 (sign flip only), 2 for W only: NOT 2 for every class; (iv) chi and the reader theta: max 0.53, joint outcomes 6 to 11.

## Predictions scored
P1 right. P2 right in kind (<= 2; only W reaches 2), but e^c is 0.2, below my 0.5 to 1. P3 wrong in detail: N2 > 2 for gluons, quark class and (16,14), exactly 2 for the doublet and the (18,12) class, 2 for W: I had expected the doublet to exceed. P4 right (W equal to 2, others classical < quantum). P5 right in kind but the quark class has rank 4, not 3, because of the one dot of size two. P6 wrong for W: the Schmidt-bound with the joint record's weights is 2 sqrt2, not the shares' 2 (see slips).

## Slips and findings
- The shares formula 2 sqrt(1+4 alpha omega) assumes the dotted sector is ONE Schmidt state of weight omega. For chi and -chi the joint record has dotted outcomes (+,-) and (-,+) which are orthogonal outcomes: the Schmidt weights are (alpha, p+, p-), not (alpha, omega). Then W, whose shares (0,1) give 2, has weights (1/2,1/2) and 2 sqrt2. The two agree only where the sign is not an outcome but a phase (a single dotted state), or for e^c (p- = 0). So 'the pair in the sense the map needs' holds in two classes by the record alone (e^c exactly; W does not match) and in the rest only if sign is read as phase, not as outcome. This is a reading to decide, not a result.
- Item (iii) in the brief expected S = 2 for the same chi a day apart: it is 2 only for W (the same numbers as item 1).
- The (g/gmax) normalisation for the quarks' size-two dot is one choice among several.

## Limits
Qutrit/ququart Bell maxima are only bounded below by the two-largest-weights formula, never computed. Classical sequences are fixed, so the classical side is exact (floats, 30^3 differences); the quantum side is a formula. The choice 'setting = shift in ticks' is the brief's; other settings (e.g. rotations) are not tested. The quantum state's phases x, y are free. No Lean, no registry record written.
