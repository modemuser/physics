# The Lean queue of the branch `cloud` (runs 2270 to 2323)

The branch worked in Python first: every finding is a package function with a test (`python -m physics.tests.run_all`).
At the end of the branch one Lean pass takes this queue, in this order. Each item names its record, the exact statement,
the Lean modules to build on, and the size. All statements are finite and exact unless marked; `decide` on the 240 roots
where it is fast enough, a hand-written certificate otherwise (no `native_decide`).

| # | Record | Statement for Lean | Build on | Size |
|---|---|---|---|---|
| 1 | CRY-NEW-45 | The hand: for every root with g = 2 sum(force) mod 5 nonzero, its occupation in {0,1}^5 has parity (-1)^N = hand; left on 100 roots, right on 100, none on 40. | `Particles/Sixteen`, `Particles/HandAndMirror`, `Particles/LabelsCarried` | small |
| 2 | CRY-NEW-48 | Pauli by structure: no two roots in the same mode state (same occupation, same hand) add to a root. | item 1 | small |
| 3 | CRY-NEW-48 | Charge and colour kept at every corner: both are linear functionals of the root, so a + h = b keeps them (a general lemma, not a check over pairs). Colourless sets of quark roots have integer charge. | `Particles/ChargeInTicks`, `Particles/ColourIsThePileOfThree` | small |
| 4 | CRY-NEW-49 | Hadron charges: Delta 2, 1, 0, -1; the decuplet's (charge, strangeness); the pi0 count N_c sum 2 T3 Q^2 = 1. Rational arithmetic on the labels. | item 3 | small |
| 5 | CRY-NEW-50 | B - L is the Cartan functional lambda (exhibited) on the four families leaving out k0; no functional gives B alone; the L roots split -1 / 0 by k0. | `Particles/Sixteen`, `Particles/SumOverSixteen` | small |
| 6 | CRY-NEW-41 | The lift: eta with eta(a+b) = eta(a) eta(b) eps(Wa,Wb) eps(a,b) exists (exhibited table); the +1 seed has period 60 with S^30 = (-1)^f, minus one exactly on the 112 roots of odd drift; flipping the first simple root gives period 30. | `Particles/ADoubletHasAnOddDaySum`, `Particles/TheTickTurnsTheFive`, `Tick/` | heavy (pairs of 240) |
| 7 | CRY-NEW-41 | Only the period-30 lift carries amplitudes on the standing roots: under period 60 an orbit of S^6 through a neutral L closes with -1. | item 6 | medium |
| 8 | CRY-NEW-44 | One standing doublet both ways: the blocks of the day with the neutral L standing (forward e x L, d x Q; reversed Q x u, ring x L(0)) and their ranks; signed stillness M v = 0 for any standing set (antisymmetry of eps). | `Masses/TheNeutralTable`, `Masses/TheUpTypeTableIsTheBrackets` | medium |
| 9 | CRY-NEW-42, 43 | The day on the electron's table is 15 times the bare corners; its singular values are 15 sqrt10, 15 tan(pi/5) x2, 15 tan(2 pi/5) x2 (characteristic polynomial of M M^T in Q(sqrt5)); the down table is the electron's once per colour (m_d = m_e). | item 6, `Masses/` | medium |
| 10 | CRY-NEW-47 | The seesaw: the ring orbit's day has an 8-dimensional kernel on L(0) + ring and none on the charged tables (rank statements); the light states scale as 1/G (an asymptotic statement: state it as the Schur complement). | item 8 | heavy |
| 11 | CRY-NEW-104 | One E8 and four: for each of the four null links n_j of E12, (delta_j - theta, a_1..a_8) with delta_j = -n_j has the Cartan matrix of affine E8; for v = sum a_j n_j, <v,v> = -2 sum_(i<j) a_i a_j (light iff one link used; all four alike -12). | `SpaceTime/FourNullLinks`, `SpaceTime/NullLinksAllStoreys` | small |
| 12 | CRY-NEW-46 | The mass-or-hop rule is a put-in (`PutIns.lean`): register it there, no proof. | `PutIns.lean` | small |
| 13 | CRY-NEW-106 | Modes at different places anticommute: with c_(x,s) = (prod_(y<x) P_y) m_(x,s) on CRY-766's two modes, {c_(x,s), c_(y,t)^dagger} = delta delta and {c, c} = 0 for any number of places (induction on places); the amplitude of electrons put in by the modes is the Slater determinant. | `SpaceTime/PauliOnTheSixteen`, `Stack/Weil16` | medium |
| 14 | CRY-NEW-120 | The spin of a level by induction: on n places with the modes of item 13, the state of k <= n electrons all spin up has S_z = k/2 and S+ gives zero on it, so S^2 = (k/2)(k/2 + 1); the full level has S = 0 and k electrons carry the spin of 2n - k holes, so S(k) = (1/2) min(k, 2n - k) for every n and k. | item 13 | medium |

Not for Lean in this pass: the lens and nexus records (CRY-NEW-40, 76 to 98; numerical, many superseded), the
superseded old-label records, and the open questions (CRY-NEW-51, 52, 66, 85, 101 to 103).
