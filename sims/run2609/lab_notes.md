# Run 2609: Koide's wheel as a table with a diagonal

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Module: `src/python/physics/particles/koide_table.py` (application side). Tests:
`src/python/physics/tests/particles/test_koide_table.py`.

## Searched first

- `registry.py find circulant`: CRY-648 (E8's coupling with a P-invariant vacuum is the circulant at d = 0, arg c = turn/4,
  masses (0, m, m)), CRY-657 (run 1680: the sum of the three events of two round the triangle of copies is
  1 + (e^{i delta} P + e^{-i delta} P^-1)/sqrt2), CRY-664 (its Lean, Physics/Masses/FamilyTriangle: Koide's 2/3 for every
  phase; the identity coefficient of the n-gon is n - 2, one only at n = 3), CRY-725 (Q = (1 + 2p)/3 with p the hop
  share of one event; the family cycle never puts a vector at 45 degrees to its image), CRY-995, CRY-1007, CRY-1230
  (N = |b/a|^2 = 1/2 never occurs on the nine-rings).
- `find Koide diagonal`, `find centre triangle`, `find 1 + uP`: nothing.
- `seen.py Koide circulant`: runs 1680, 1689, 1731 and CRY-1230; `seen.py Koide diagonal / centre triangle / Gram Koide`:
  nothing.
- The package: no object for the event of two (a 2 x 2 Hermitian involution) and no circulant; `hand_pairing` assumes
  Koide's form with r = 1 (its "triangle" law names "three events of two round the triangle of families" without
  building them); `family_wheel` (run 2603) has the triangle x + lambda_j with |x|^2 = 2 |lambda|^2 = 4/3; the Dirac
  table (`mixing.family_matrix`) has zero diagonal.

What is new relative to CRY-657/664: the events of two are built from the package's family cycle (the fused hour w
carries family 1 -> 2 -> 3) with the phase from hand_pairing's law; they are shown equal to the triangle's
centre-and-arm table (family_wheel's lengths); the Gram tables of the same triangle are computed beside them, so which
construction gives which Q is on record; the Dirac table is placed exactly as the circulant with no diagonal.

## The chapter (the test list, written before the code)

Facts (pass, exact where possible):
- F0a the form: a Hermitian table commuting with the family cycle P is d 1 + c P + conj(c) P^-1; eigenvectors the
  cycle's modes (w^(jk)), w = spiral(1/3); eigenvalues d + 2|c| cos(arg c + k turn/3). The Dirac table is this with
  d = 0, |c| = ENTRY, arg c = turn/12 mod turn/6, up to separate phases on rows and columns; with one basis on both
  sides it is i times it.
- F0b equipartition: tr T = 3d, tr T^2 = 3d^2 + 6|c|^2, Q = (1 + 2|c|^2/d^2)/3; Q = 2/3 iff the staying part
  ||d 1||^2 equals the moving part ||c P + conj(c) P^-1||^2 (Frobenius); for the events of two this is CRY-725's
  hop share one half in each event.
- F1 the circulant law exactly (sympy symbols).
- F2 the triangle's tables, each with its exact diagonal, off-diagonal and Q: the real Gram, the Hermitian Gram (the
  family plane complexified), the Gram with the hand, the centre-and-arm table.
- F3 the phase: arg c = alpha omega at the joined pairs' |u| (hand_pairing), 2/9 rad for the leptons, entered as
  spiral(delta/turn); delta/turn is not a ratio of whole numbers.
- F4 CRY-664's object: the three events of two round the family cycle equal 1 + (u P + conj(u) P^-1)/sqrt2, and equal
  the centre-and-arm table divided by |x|.
- F5 the masses that follow for leptons, down and up (own numbers, one round).

Targets (expected failures until reached):
- T1 Koide's Q = 2/3 for the charged leptons from a table the package builds, no r put in (measured Q within 2 errors).
- T2 Brannen's phase from the table equal to the measured one to 1e-4.
- T3 m_mu/m_e and m_tau/m_mu within 1e-3 of measured.
- T4 the order e < mu < tau with the mass states assigned to the families.
- T5 the down quarks from the same table with their own |u|, within the PDG errors at one scale.
- T6 the up quarks likewise.

Predicted before running: F0a: the Dirac table is the d = 0 circulant at arg c = turn/12 up to row and column phases,
not up to one basis. F2: real Gram Q = 1/2, Hermitian Gram Q = 5/9, centre-and-arm Q = 2/3. T1 to T3 green with the
events table; T4 red (a circulant's states are spread evenly); T5, T6 red (Q stays 2/3; the quarks' Q is about 0.74,
0.87 at one scale, and hand_pairing's delta for the quarks is about 1/4).

## Red

First run: ImportError (no `physics.particles.koide_table`): every test red.

## Results (green: 17 facts and T1 to T3; expected failures: T4, T5, T6)

F0a, the form. The general Hermitian table commuting with P (solved exactly) is d 1 + c P + conj(c) P^-1; the modes
v_k = (w^(-jk))_j along the cycle, P v_k = w^k v_k, eigenvalues d + 2|c| cos(arg c + k turn/3) (exact at symbolic d, |c|,
arg c; the brief's (1, w^k, w^2k) is v_(-k), the label k -> -k is the hand). The Dirac table (mixing.family_matrix,
all three sectors): zero diagonal, |entries| = ENTRY, cycle invariant -1, so arg c = turn/12 mod turn/6; with separate
phases on rows and columns it IS circulant(0, ENTRY spiral(1/12)), eigenvalues ENTRY(-sqrt3, 0, sqrt3); with one
basis on both sides it is NOT that circulant (its cycle phases arg(M12 M23 M31)/turn are {0, 1/2}, the Hermitian
circulant's {1/4, 3/4}); it is i times it. So: the Dirac table is i (c P + conj(c) P^-1) at arg c = turn/12, d = 0.

F0b, equipartition. tr T = 3d, tr T^2 = 3d^2 + 6|c|^2, Q = (1 + moving/staying)/3 with staying ||d 1||_F^2 = 3d^2 and
moving ||c P + conj(c) P^-1||_F^2 = 6|c|^2: Q = 2/3 iff staying = moving. CRY-725's "2/3 is hop share one half" is the
same statement for the sum of three events of two: each event H = cos t sigma_z + sin t sigma_x splits cos^2 t : sin^2 t;
in the sum the cos t on the diagonal cancel round the cycle, the staying part is the idle family (3) and the moving
part 6 sin^2 t; equal iff sin^2 t = 1/2. F0b is the general form (any Hermitian circulant), CRY-725 its case for events.

F1: the circulant law exactly (sympy). Q of the ratio 1/2 is 2/3.

F2, the triangle as tables (exact; |x|^2 = 4/3, |lambda|^2 = 2/3 on all fifteen kinds):
    real Gram <v_j, v_k>                    d = 2, c = 1, |c|/d = 1/2, eigenvalues (4, 1, 1)       Q = 1/2
    Hermitian Gram |x|^2 + Lambda_j conj(Lambda_k)  d = 2, |c|^2 = 4/3, eigenvalues (4, 2, 0)    Q = 5/9
    Gram with the tick's hand, G + i h      h not cyclic (one family pair has h = 0): no circulant   Q = 11/18
    centre and arm |x| 1 + |lambda|(u P + conj(u) P^-1)   |c|/d = 1/sqrt2, staying 4 = moving 4   Q = 2/3
The Hermitian Gram is the event of two whose axis is the corner (hop share |lambda|^2/|v|^2 = 1/3, CRY-725's
(1 + 2p)/3 = 5/9). |lambda|^2/|x|^2 = (n - 1)/(n + 1) for the simplex of A_(n-1)'s n on roots of norm 2: one half
only at n = 3. So the triangle's own lengths give Koide's ratio exactly when the centre's length is the staying entry
and the arm's full length sits on each hand (staying 3|x|^2 = moving 6|lambda|^2); the Gram tables, which count the arm
once across both hands, give 1/2 and 5/9.

F3, the phase: arg c = alpha omega at the joined pairs' |u| (hand_pairing): leptons 2/9 (|u| = 1/3), down 650/2601
(|u| = 1/51), up 546/2209 (|u| = 5/47); entered as spiral(delta/turn); delta/turn is irrational (sympy), so the phase is
the observer's angle in radians, not a part of the turn.

F4, CRY-664's object: the event of two s [[1, conj u], [u, -1]] is a Hermitian involution and H^2 = 1 with diagonal and
off-diagonal of one size fixes s^2 = 1/2; the three events round the family cycle (the fused hour's order) equal
1 + s (u P + conj(u) P^-1) exactly, and equal the centre-and-arm table divided by |x|. The event's 1/sqrt2 (two in a
pair) and the triangle's |lambda|/|x| (three families, roots of norm 2) are one number from two counts.

F5, the masses (one table, each sector at its own phase; Q = 2/3 for all; every state has share 1/3 on each family;
the heaviest is the cycle-symmetric mode):
    leptons  delta = 2/9          m_mu/m_e = 206.77032, m_tau/m_mu = 16.818047   (measured 206.76828, 16.817715;
                                  relative 9.8e-6, 2.0e-5)
    down     delta = 0.249904     m2/m1 = 2665, m3/m2 = 14.72   (measured at one scale 19.77, 48.9)
    up       delta = 0.247171     m2/m1 = 1736, m3/m2 = 14.91   (measured at one scale 556, 199)

Targets: T1 green (table Q = 2/3; measured 0.6666646 +- 4.9e-6, 0.4 errors). T2 green (2/9 against 0.2222246 +- 6e-6).
T3 green (9.8e-6, 2.0e-5). T4 expected failure: a circulant's states are the cycle's modes, share 1/3 on every family.
T5, T6 expected failures: Q = 2/3 in every sector, while the quarks ask r/sqrt2 = |c|/d = 0.78 (down), 0.90 (up) at one
scale, and alpha omega at the quarks' |u| is near 1/4 against 0.105 (down) and 0.061 (up).

Guide only (measured_demand, never fed back): |c|/d asked by the measured triples: leptons 0.707105, down 0.773 (quoted)
0.781 (one scale), up 0.879 / 0.898; delta asked: 0.2222246, 0.1096 / 0.1048, 0.0745 / 0.0609.

## Slips

- The modes were first written (w^(jk)), the eigenvalue then read cos(arg c - k turn/3): the modes are (w^(-jk)) for
  the stated law; the brief's labelling is the other hand.
- sympy's arg(a spiral(g)) does not simplify to g: the eigenvalue is written d + 2 Re(c spiral(k/3)).

## Limits and what the green rests on

- T1 to T3 are green with the events-of-two table. Of the four tables the triangle gives, the events table (equal to
  the centre-and-arm table) is the one with Q = 2/3; the real and Hermitian Grams give 1/2 and 5/9. That the root of
  the mass operator is this table, and not a Gram, is the construction this run takes (hand_pairing's "triangle" law
  names it); it should be a Setting in config, priced, if kept (not added here).
- The table is not the Dirac table: its diagonal is the idle family (or the centre x), not a Dirac entry joining a
  family to its own singlet, which stays zero (run 2604).
- The phase rule (hand_pairing) was fixed on the leptons; on the quarks it gives near 1/4 rad, and the table cannot
  move Q off 2/3: the quarks need a different staying-to-moving balance and a smaller phase.
