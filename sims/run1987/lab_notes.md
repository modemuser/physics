# Run 1987: what the mass tables on file predict whatever the unknown amounts are

7 Dec. One exact exploratory run; a falsification run. Files: `predictions.md` (closed before computing), `run.py`,
`out.txt`, `results.json`, `draft_record.json`. Tick's own labels (`physics.labels.tick_frame_label`), standard order, one
colour, the standard sign of the bracket, the lifts and kept sectors of runs 1966 and 1968 (Q, e^c: i and 1; u^c,
five-bars: -i and 1). Run 1968's preamble is executed from its source; run 1984's ring-of-five numbers are copied.

## Searched first
`registry.py find` 'mass relation amounts', 'bottom tau ratio'; `seen.py` 'sum rule down equals lepton', 'resultant
elimination mass table'. Found: the tables themselves (CRY-1626, CRY-1629, CRY-1632, CRY-1704, CRY-1742, CRY-1747; the
joining root CRY-1622), each with a line in words that its pattern does not look like the measured one (a guide); CRY-998
on hierarchies; CRY-846 on mixing. Not found: the amount-free relations of a table stated as identities among the nine
masses, their count, or a test of them one by one against the files. NEW relative to CRY-1704 and CRY-1742 (class C's
polynomials): the relations in masses, the count tied and free, the one mixing angle and its closed form, the tests.

## What was tested
For each table: the spectra rederived from the run's code (not copied from a note); the number of amounts the masses see
(exact rank of the Jacobian of the symmetric functions of the mass^2); the relations (a lex Groebner basis where it
finished, otherwise stated by hand and checked by exact substitution); the test of each relation against the measured
values on file; a verdict; for class C the mixing.

## Tied or free
STRUCTURE (section 0 of `out.txt`, exact): the up table Q x u^c contains only the field's components on the opposite
neutral doublet roots; its conjugate block (opposite of u^c) x (opposite of Q), and the down and lepton tables, contain only
the components on the roots. The up-type block on states and their opposites, [[0, M], [M', 0]], is (anti)hermitian exactly
when each root's component is the compact form's conjugate of its opposite's, phi(h) = -sgm conj phi(-h) (solved entry by
entry, ten of ten). So: ONE operator ad H with one number per root vector and real masses gives TIED amounts,
|phi(-h)| = |phi(h)|; this is what runs 1963 to 1984 computed. FREE needs two operators (the up term and the down term as
different fields on the same roots). ASSUMPTION made here: neither is forced by anything on file, so both are done.

## Measured values (all from files; a comparison, after the structure)
`sims/run1926/pdg/`: Q002 u 2.16(7) MeV, Q001 d 4.70(7) MeV, Q003 s 92.9(7) MeV, Q004 c 1.2729(45) GeV, Q005 b 4.186(6) GeV,
Q007 t 172.60(27) GeV (entry 't-Quark Mass (Direct Measurements)'), S003 e 0.51099895069 MeV, S004 mu 105.6583755 MeV,
S035 tau 1776.93(9) MeV. Mixing: `notes/literature/pdg-ckm-2026.md` (global fit). The quark files state NO scheme or scale
(type 'OUR EVALUATION'): which scheme each holds is not on file (the PDG's convention, said from the convention and not
from a file: light quarks at 2 GeV, c and b at their own mass, t direct). The repo has no running. So: ratios within one
kind are tested at tolerance 1.3 (stable); a quark against a lepton at 2 (not stable); an up against a down quark at 2
(the files hold different scales). Tolerances were fixed in `predictions.md`.

## Results

The spectra (all [P]: exact identities, checked by substitution; r^2 = a^2 + b^2 + c^2):

- T1: up (0, r, r); down = lepton (v, v, sqrt(v^2 + r^2)) with the five-bar on {4,X} kept, (v, v, v) without it.
- T2: up (a, r, r, 0); down = lepton (r, a, a, sqrt(a^2 + r^2)), r^2 = v^2 + c1^2 + c2^2 (four generations).
- T3 A: up (v, B, 0); down = lepton (B, v, sqrt(v^2 + B^2)).
- T3 B: up (m1, m2, 0), m1^2 + m2^2 = A^2 + B^2 + v^2/2, m1 m2 = |AB - v^2/4|; down = lepton (m1, m2, sqrt(A^2 + B^2)).
- T3 C: with A = u1 - u2, v^2 = 2 u1 u2, B = uB the up polynomial is (x - uB^2)(x - u1^2)(x - u2^2) and the down
  polynomial (x - (u1 - u2)^2)(x - uB^2)(x - (uB^2 + u1^2 + u2^2 - u1 u2)). So, tied:
  m_d = { u1 - u2,  uB,  sqrt(uB^2 + u1^2 + u2^2 - u1 u2) }: one down mass is the DIFFERENCE of two up masses.
- T5: up (m1, m1, m2, m2, 0); down = lepton (sqrt(m1^2 + m2^2), m1, m1, m2, m2); m1^2 + m2^2 = 5(a^2 + b^2),
  (m1 m2)^2 = 5(a^2 + ab - b^2)^2 (five generations).
- T4, no amount: S_sum up (2250, 2250, 900), down = lepton (2250, 2250, 1800); T_sum up 13500 (2, sqrt19 - 1, sqrt19 + 1),
  down = lepton with the joining root on {4,X}: (13500, 13500, 54000) (not on file before).
- T4, with amounts: up = M(a, b, c) + eps S_sum, down = v D0 + eps S_sum.

Mixing ([P]):
- T1: the up state without mass, (-a, b, c), is the heaviest down state: D D^+ - v^2 = n n^T. The lightest up type sits
  wholly on the heaviest down type for all amounts.
- T3 A, B: U U^+ and D D^+ commute: no mixing for any amounts.
- T3 C: one generation is unmixed for all amounts (up mass B on it, down mass A); the other two turn by ONE angle,
  tan(theta_u) = sqrt(u2/u1) exactly (the square root of the ratio of the two up masses of the mixed pair),
  tan(theta_d) = sqrt2 A/v = A / sqrt(m_d3^2 - A^2 - B^2), theta = theta_u +- theta_d (tied: +, with A = u1 - u2).
  Four elements of |V| are 0 and one is 1.

## What it says

| table | amounts the masses see | relations (observables - amounts) | tests | verdict |
|---|---|---|---|---|
| T1 (v; a, b, c) | v, r: 2 tied, 3 free | 9 - 2 = 7: m_u1 = 0; m_u2 = m_u3; m_d1 = m_d2; m_d3^2 = m_d1^2 + m_u3^2; lepton = down (3). Free: 6 | zero FAIL (m_u is 31 errors from 0); up pair FAIL (136); down pair FAIL (19.8); cross FAIL (3.28); lepton = down FAIL; mixing FAIL | excluded, tied and free |
| T2 (one mirror) | a, r: 2 | 12 - 2 = 10; any three of the four up masses hold a zero or an equal pair | zero FAIL; pair FAIL; lepton = down FAIL | excluded, tied and free |
| T3 A | v, B: 2 tied, 4 free | 7: m_u1 = 0; two down = two up; m_d3^2 = m_d1^2 + m_d2^2; lepton = down. Free: 5 | zero FAIL; m_b/sqrt(m_s^2 + m_d^2) = 45 FAIL; b = c, d = u: 3.29, 2.18 FAIL; lepton = down FAIL; no mixing | excluded, tied and free |
| T3 B | A, B, v: 3 tied (4 with the phase), 6 free | 6: m_u1 = 0; two down = two up; lepton = down. Free: 4 | zero FAIL; 3.29, 2.18 FAIL; lepton = down FAIL; no mixing | excluded, tied and free |
| T3 C | A, B, v: 3 tied, 6 free | tied 6: the three down masses from the three up masses; lepton = down. Free 3: lepton = down, and the bound m_d3^2 >= m_d1^2 + m_d2^2 | tied: best of 18 assignments off by 1840, 2.18, 41 FAIL. Free: bound PASS; lepton = down FAIL; mixing FAIL as an exact statement | tied: excluded. Free: the six QUARK MASSES pass; leptons and mixing fail |
| T5 (ring-of-five amounts) | a, b: 2 | 15 - 2 = 13; any three of the five up masses hold a zero or an equal pair | zero FAIL; pair FAIL; lepton = down FAIL | excluded, tied and free |
| T4, no amount | none | every ratio a pure number | smallest ratios 0.4, 0.8, 0.373, 0.25 against 1e-5 to 6e-2: FAIL (factors 4 to 32000) | excluded |
| T4, with amounts | a, b, c, eps, v: 4 seen of 5 | 9 - 4 = 5; up: no equality but middle/heaviest >= 1/3; down, lepton: one relation each | m_c/m_t = 0.0074: a factor 45 under the bound FAIL; down best case off by 37, lepton by 14 FAIL | excluded (and see the limit on signs) |

Proof and comparison apart. PROVEN here (exact algebra on the runs' tables): the spectra, the counts, the relations, the
commuting of A and B, the block form and the angle of C, the alignment in T1. BY HAND: the bounds of class B; the bound
1/3 of T4 (Fan and Hoffman, Weyl; a scan of 200000 amounts found nothing under 0.63). COMPARISON: every PASS and FAIL.

What the tables have in common. (1) Lepton = down is an identity in every table built from the bracket alone, because the
joining root is colourless and the kept sectors are the same for a quark and a lepton; measured, the ratios within a kind
differ by 10.5 (d/s against e/mu) and 0.37 (s/b against mu/tau), which no running repairs. This one relation excludes all
of them, tied or free. (2) Every table but class C has an up-type zero, an equal pair, or both: the antisymmetry of the
bracket (CRY-1626) survives one mirror, classes A and B and the ring of five. (3) Class C is the only table whose failures
are all of the kind 'two terms share an amount': with FREE amounts for the up and the down terms its six quark masses are
unconstrained but for m_b^2 >= m_s^2 + m_d^2. What it then still says is sharp: lepton = down, and a mixing table with one
angle whose up part is exactly arctan sqrt(m_light/m_heavy). (4) The symmetric ring-of-five term has no small number in it.

The smallest change that removes each failing relation, as a change to the operator:
- lepton = down: a term that tells a quark from a lepton (an amount weighted by a charge that differs between them, e.g.
  B - L, which own time T carries, CRY-1735; or a joining root that is not colourless). An added term can do it: in T4 with
  amounts the lepton table is the down table with v -> -v, so lepton = down already fails as an identity there.
- the up zero of T1, A, B, T5: a second, non-antisymmetric term (the two mirrors with the joining root off both pairs:
  class C; or a symmetric term).
- the up-down relations of class C: independent amounts for the up and the down terms (two operators).
- class C's zeros in |V|: a third amount that joins the unmixed generation to the others (the amounts on the pairs the
  mirrors do not fix are projected out; a kept sector that is not an eigenstate of both mirrors would do it).

Amounts (a FIT, said so; only class C's quark sector with free amounts passes, so only that; three masses, three amounts
each, no residual on the quarks). Up, the three choices of the unmixed up mass B_u: (B_u, A_u, v_u) =
(m_u, m_t - m_c, sqrt(2 m_t m_c)) = (2.16, 171331, 20962) MeV; (m_c, m_t - m_u, sqrt(2 m_t m_u)) = (1272.9, 172601, 863.5);
(m_t, m_c - m_u, sqrt(2 m_c m_u)) = (172604, 1270.7, 74.2). Down: {A, B} = {m_d, m_s} = {4.7, 92.9},
v = sqrt(2(m_b^2 - m_s^2 - m_d^2)) = 5918.4 MeV, v/m_b = 1.41386 (sqrt2 less 3 parts in 10^4). Ratios, first choice:
A_u : B_u : v_u = 1 : 1.26e-5 : 0.122; A : B : v = 1 : 19.8 : 1259; v_u/v = 3.54. Residual on what was not used: the
leptons, m_e/m_d = 0.109, m_mu/m_s = 1.14, m_tau/m_b = 0.424; fitted to the leptons instead v = 2508.5 MeV,
v/m_tau = 1.41171. Residual on the mixing: best of the six assignments (u with d unmixed) 3 of 9 elements within 1.3; its
one angle sin(arctan sqrt(m_c/m_t) + arctan(m_d/..)) = 0.0867 sits at |V_cb|, |V_ts| (measured 0.0419, 0.0412: off by 2.07,
at mixed scales), and the Cabibbo angle is 0 against 0.225. One element lands inside the tolerance in another assignment
(c with d unmixed: 0.00466 against |V_ub| = 0.003763, factor 1.24) while |V_cd| = 1 there: not a pass.

## Predictions that FAILED
- P7 ('every table has lepton = down as an identity'): false for T4 with amounts: lepton(v) = down(-v).
- P6 (the elimination finishes): it did not finish in 45 s for T2, T3 C, T5 and T4's down relation; those relations are by
  hand and checked by substitution, and T4's down relation is not in closed form (the masses are |v + 2250 eps| and the
  roots of a quadratic; tested by a scan of the one-parameter curve).
- P5 in part: T_sum for the down type and the lepton was not predicted (13500, 13500, 54000).
- Not predicted: in class B the masses see one phase of complex amounts (a fourth amount); in A and C phases drop out.
- P13 was a guess and held (one unmixed generation; one angle, a function of masses). P9's 'factor 2 to 3 on one relation'
  held (2.18). P12 held. All others held.

## Slips
- First pass: the test whether U U^+ and D D^+ commute printed None for class C (sympy could not decide without
  simplifying); fixed and rerun; the commutator is sqrt2 A v^3/4 in the mixed block.
- The first pass was moved to the background by the shell's limit; the patched script was run once more whole (199 s).

## Limits
- The kept sectors, which mirrors, and which J are run 1966/1968's choices by hand; same-sign kept sectors (ranks 2, 2, 2,
  CRY-1742) were not redone. Only one representative of each class was computed here (the 150 cases are run 1968's).
- T4 with amounts adds a table of brackets (M changes by signs of rows and columns when root vectors change sign) to a
  table of numbers (S_sum does not). Over the 32 sign patterns a scan found middle/heaviest never under 0.25, so the
  verdict stands in the scan; but the bound 1/3 is proven only where M stays antisymmetric, and the candidate needs a rule
  for the signs before it is one table. This bears on CRY-1747 (3).
- Quark masses: schemes and scales as the files hold them, not at one scale; the tests that hang on that are marked.
- Complex amounts were checked at three points per class, not symbolically.
- Not Lean. The comparisons are in floats.

## Next
The derivation that would matter most: what tells a lepton from a down quark in the joining term. Every table fails on
lepton = down and nothing on file breaks it; own time's B - L term (CRY-1735) is the nearest object that differs between
them. Second: whether one operator or two (tied or free) is forced, since class C's quark sector lives or dies on it.
