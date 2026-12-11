# Run 1987: predictions, written before any computation of this run

Count and test: what the mass tables on file predict whatever the unknown amounts are. A falsification run: nothing is fitted
to make a table pass; a table that fails is reported as failed.

Searched first (registry.py find 'mass relation amounts', 'bottom tau ratio'; seen.py 'sum rule down equals lepton',
'resultant elimination mass table'): the tables are CRY-1626, CRY-1629, CRY-1632, CRY-1704, CRY-1742, CRY-1747 (and CRY-1622
for the joining root); each of them notes in words that its pattern 'does not look like' the measured one (a guide), and
CRY-998 (run 1833) compares hierarchies. No record states the amount-free relations of a table as identities among the nine
masses, counts them, or tests them one by one against the files. That is what is new here.

What I already know from the records (so these are not blind): the mass^2 polynomials quoted in the records. The relations
below marked (hand) were derived by hand from those quoted polynomials before running anything.

## Tolerances, fixed now
- A relation between masses of ONE kind (ratios stable under running: leptons exactly; quark/quark ratios, since QCD's
  running is the same for all quarks, up to thresholds): PASS if the two sides agree within a factor 1.3.
- A relation between a quark and a lepton mass (not stable; the repo has no running): PASS within a factor 2; said to be
  scale-dependent each time.
- A relation between an up-type and a down-type quark mass: quark/quark, but the files hold different scales for different
  quarks (see lab notes), so factor 2.
- A predicted zero mass: FAIL if the file's value is more than 5 of its own errors from zero.
- A predicted equal pair: FAIL if the ratio of the two closest measured masses of that kind is beyond the factor above.
- Mixing: a predicted |V_ij| against the file's value: factor 1.3.
- Where an assignment of generations is free, every assignment is tried and the best reported with the number tried.

## Tied or free (question 1)
P0. The runs' code ties them: the down and lepton tables use the compact form's conjugate of the field whose components on
the opposite roots make the up table (one field H in the real form, so ad H is one anti-hermitian operator on the 248). I
expect: tied = 'the mass operator is ad H for ONE real H'; free = 'each block is its own table' (two fields, as in models
with two doublets). I will do both. I do not know which the structure forces.

## Counts and relations (questions 1, 2)
P1. T1 (v on {4,X}; a, b, c on the three pairs inside 1, 2, 3; tens at 1, 2, 3). The spectra see only v and
r = sqrt(a^2+b^2+c^2): 2 effective amounts, 9 - 2 = 7 relations: m_u1 = 0; m_u2 = m_u3; lepton = down (3);
m_d1 = m_d2; m_d3^2 = m_d1^2 + m_u3^2 (with the five-bar on {4,X} kept; without it m_d1 = m_d2 = m_d3 and r drops out of
the down type). Free: 3 amounts, 6 relations.
P2. T2 (one mirror, four generations): up (a, r, r, 0), down = lepton (r, a, a, sqrt(a^2+r^2)): 2 amounts for 12 masses:
10 relations. Whichever three of the four are the measured ones, the up type keeps a zero or an equal pair.
P3. T3 A: up (v, b, 0), down = lepton (b, v, sqrt(v^2+b^2)): 2 amounts, 7 relations. T3 B: 3 amounts, 6 relations:
m_u1 = 0, two down masses equal the two up masses, lepton = down (3). T3 C (hand): 3 amounts, 6 relations: lepton = down
(3); with the up masses u_B and u_1 > u_2: one down mass = u_B; one down mass = u_1 - u_2 (from A^2 + v^2 = u_1^2 + u_2^2,
v^2 = 2 u_1 u_2); the third: m^2 = u_B^2 + u_1^2 + u_2^2 - u_1 u_2.
P4. T5 (ring-of-five-invariant amounts, five generations): up (m1, m1, m2, m2, 0), down = lepton
(sqrt(m1^2+m2^2), m1, m1, m2, m2); 2 amounts.
P5. T4: the tables without an amount are pure ratios: S_sum up (5/2, 5/2, 1), down = lepton (5/4, 5/4, 1); T_sum up
(2, sqrt19 - 1, sqrt19 + 1); single characters have a zero. With amounts (kappa M + S_sum for the up type; hand): the
symmetric part's eigenvalues bound the singular values from below and Weyl's inequality bounds the largest from above, so
middle/heaviest >= 1/3 for every amount. I expect the scan to agree; the bound itself is by hand.
P6. The elimination (a Groebner basis in sympy on the coefficients of the mass^2 polynomials) finishes for every table and
the number of independent relations equals 9 (or 12, 15) minus the rank of the Jacobian. Not sure it finishes for class B.

## Tests (question 3) and verdicts (question 4)
P7. Every table has lepton = down as an identity, and it FAILS: within-kind ratios d/s against e/mu differ by about ten.
(I know the measured ratios roughly from the records' guide lines: CRY-1747 quotes them.)
P8. T1, T2, T3 A, T3 B, T5 are excluded by an up-type zero, tied or free. T1, T2, T5 also by an equal pair.
P9. T3 C tied: fails the up-down relations in every assignment (the best within a factor of about 2 to 3 on one relation,
far off on the others). T3 C free (independent amounts for the up and the down terms): the quark sector has no equality
left, only m_d3^2 >= m_d1^2 + m_d2^2, which holds: the quark sector survives; lepton = down still fails.
P10. So I expect NO table to survive whole; the only thing left to solve for amounts is class C's quark sector with free
up and down amounts (3 masses, 3 amounts each: no residual to report except the leptons).
P11. T4 fails: no small ratio; with amounts the bound 1/3 against the measured c/t.

## Mixing (question 6)
P12. T1: the up state without mass has shares a^2 : b^2 : c^2; I expect the heaviest down state (through the five-bar on
{4,X}) to be the same state, so the lightest up sits wholly on the heaviest down: |V_ub| = 1 for all amounts: FAIL.
P13. Class C: I do not know whether U U^+ and D D^+ commute. Guess: they share the state on which B sits (one generation
unmixed for all amounts), and the other two mix by an angle that is a function of mass ratios only (since A, v are fixed by
masses): then there is a mixing-mass relation with no amount left. I do not know its form.

## Fit (question 5)
P14. Only if something survives. For class C's quark sector with free amounts I expect, up: B' one of the three, A' = the
difference of the other two, v'^2 = twice their product; down: A, B the two light ones, v^2 = 2 (m_b^2 - m_s^2 - m_d^2).
