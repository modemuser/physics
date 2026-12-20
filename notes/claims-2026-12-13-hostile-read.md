# Hostile read of the claims ledger of 13 Dec 2026

Read against `registry/results/crystal.jsonl` (CRY-NEW-1 to 187 and the older records the ledger leans on: BOT-126,
CRY-888, CRY-1238, CRY-1554, CRY-1676, CRY-1854), the lab notes of runs 2373 to 2398, `src/python/physics/config.py`
(the price list, `measured_reals()`) and the book's constants section. No file other than this one was touched.

One general point first. In the registry nearly every CRY-NEW record has status `computed`; none is Lean. The ledger's
X means "an exact count on the model". That is fair for integer and rational results (CRY-NEW-64, 100, 184, the trace
in 185, the spins and degeneracies in 186 and 187). It is not fair where the exact arithmetic runs on put-in numbers
(CRY-NEW-158) or where the values come from numerical eigenvalues (the pulls 30.524..., 16.78..., 14.39...: C). Only
four items in the ledger rest on Lean: the modulation (CRY-1854), the 120 (CRY-888), the day vector (CRY-1676) and the
link form with its sign rule (CRY-1238).

Verdicts: **stands**, **stands with change**, **soften**, **withdraw**.

---

## A. The modem

**A1. The observer's angle, αω = (1 - u²)/4, 2/9 at the thirds (R, BOT-126).** *Stands with change.*
BOT-126 is an adoption. Its own note says it was "not derived and not tested", and that on the map 4αω is "never an
angle or a phase rate". The identity αω = (1 - u²)/4 with u = ω - α is algebra.
New wording: "Adopted as a working description, not derived (BOT-126): the observer's angle moves each tick by
αω = (1 - u²)/4, which is 2/9 at the thirds. The identity is algebra; reading it as an angle is the adoption."

**A2. The observer's depth: Mercator's lens, sech² y, carriers at sech^(m_d) y with m_d = 2, 6, 10, +6.96 a day at E12
(C/R, CRY-NEW-40, 76 to 99).** *Soften.*
- The cited range includes records the ledger itself withdraws (76, 77, 82) and two failed ones (83, 89). Records 90
  to 92 rest on the old labels' zero mode, which is retired; with the one label set there is "no zero mode, no
  hierarchy" (CRY-NEW-90 open). Record 85 is untested.
- What stands:
  - the conformal factor of the sphere in Mercator's row is sech² y (CRY-NEW-78, by hand). This is classical: the
    Gudermannian, sin λ = tanh y.
  - the lowest surviving harmonics m_d = 2, 6, 10 on the 240 roots (CRY-NEW-90, computed exactly).
  - the boost-plane depth y0 + k ln λ_n (CRY-NEW-94, 98). The +6.96 is 30 ln λ_12 = 6.963.
- Put in: that the lens is the modem's (CRY-NEW-78 open), and that a carrier reaches depth y with weight
  sech^(m_d) y, the l = m Poeschl-Teller mode (CRY-NEW-79 open).
- Not found: what fixes the depth (CRY-NEW-94, 103 open).
New wording: "The fish-eye is Mercator's projection read through the exponential: its weight is sech² y, the classical
stereographic-Mercator relation (CRY-NEW-78). Under the 240 roots the lowest surviving harmonics of the three
sub-screens are m_d = 2, 6, 10 (CRY-NEW-90, exact). If each carrier is read as its l = m wave, it reaches depth y with
weight sech^(m_d) y (put in). After k turns of E_n's Coxeter boost the depth is y0 + k ln λ_n, that is 30 ln λ_12 = 6.96
a day at E12 (CRY-NEW-94, 98). What sets the observer's depth is open (CRY-NEW-103). With the one label set the lens
gives no mass hierarchy (CRY-NEW-80, 82, 90)." Cite CRY-NEW-78, 79, 86, 90, 94, 98, not "76 to 99".

**A3. α_em = αω/ℸ = (1 - u²)/ℶ, exactly 1/128 at the hinge (X, CRY-NEW-158); screening carries it to 137.036 to about
1e-4 (C, CRY-NEW-160 to 163).** *Soften.*
- The X belongs to the arithmetic only.
  - α_em = α_W sin²θ_W is the textbook tree relation.
  - sin²θ_W = αω = 15/64 at the hinge (5/8, 3/8) misses the measured 0.2312 by 1.4 per cent (CRY-1554).
  - α_W = 1/30 is "a count match (put in)" (CRY-NEW-158 open). The hostile read shows it equals 1/(128 x 15/64), i.e.
    it was solved from the target (CRY-NEW-171 item 4). The two 1.4 per cent misses cancel by construction.
  - 127.951 is the MS-bar value at M_Z; the on-shell value is 128.956 (CRY-NEW-160). "Exactly 1/128" matches only one
    scheme.
- The route to 137.036 is standard one-loop QED vacuum polarisation. The ledger's "to about 1e-4" is the precision
  ceiling of that route (CRY-NEW-163), not an achieved agreement. E_h = 185 GeV = 197 m_N was solved so that the sum
  gives 137.036 (run 2377: "137.036 needs the machine's energy E_h = 185.0 GeV"). So the 137.036 is an input.
- Further inputs:
  - the lepton places come from Koide's formula with Brannen's phase 2/9, which are published (Koide 1982,
    Brannen 2006; noted in CRY-NEW-171 item 4). CRY-NEW-161's "the package's own" is wrong on this point.
  - the quark place m_N/3 is a reading tuned against Δα_had = 0.0276, a value taken from memory.
  - the top mass is measured.
- What is left as content:
  - the scale needed lands near the electroweak scale (185 GeV against v/√2 = 174 GeV, 6 per cent).
  - one effective quark mass, m_N/3, reproduces Δα_had to 0.4 per cent. This is close to the constituent-mass
    estimates of the hadronic vacuum polarisation (possibly known).
- Known: QED running (Uehling 1935, textbook). Koide and Brannen.
New wording: "Taking α_W = 1/ℸ (a count chosen with 1/128 in view) and sin²θ_W = αω = 15/64 at the shares (5/8, 3/8),
1/α_em = 120/(1 - u²) = 128, against 127.951 (MS-bar at M_Z); each factor misses by 1.4 per cent in opposite
directions (CRY-NEW-158, 171). Standard one-loop screening carries 1/128 to 137.036 if the leptons sit at Koide's
places with Brannen's phase 2/9 (published), the five quarks at one effective mass m_N/3, the top at its measured mass,
and the machine's scale at E_h = 185 GeV. E_h is solved from 137.036, so this is a consistency, not a prediction
(CRY-NEW-160 to 163). The route cannot do better than about 1e-4. The content is that E_h lands near the electroweak
scale." Status: P (α_W, hinge), C (running), R (m_N/3).

**A4. The working rule: fractions belong to the machine; a measured non-fraction is a machine fraction seen through the
modem (R).** *Stands with change.*
A referee will call this unfalsifiable as stated: any real number can be written as a fraction plus a modem gap. Give
it its test.
New wording: "Our working rule, a heuristic and not a result: ... It has content only where the modem's gap is
computed from the structure with nothing solved from the target. So far no such case exists (for α_em the gap 9.036 is
reached only by solving E_h, CRY-NEW-163)."

**A5. Modulation on one block: bits mod 2, 3, 5 with no mixed part (L); 1/T = ln N = -2φ.** *Stands with change.*
- The Lean record is CRY-1854. The ledger should cite it, and say that "no mixed part" follows from the tick's
  eigenvalues (orders 1, 2, 3, 5: ranks 1, 1, 2, 4; CRY-NEW-86).
- In "-2φ" the φ is the rapidity atanh u, not the golden ratio. The papers write √5 as φ, so this is a collision of
  symbols.
- 1/T = dH/dω = ln(α/ω) is the textbook temperature of a two-level system (CRY-NEW-18, computed).
New wording: "... (L, CRY-1854). The stream's temperature is that of a two-level system, 1/T = ln(α/ω) = ln N = -2η
with η = atanh u the rapidity (textbook; CRY-NEW-18)." Use η, or any letter other than φ.

**A6. The strong coupling: one-loop running is straight on the Mercator; 1/α_s = ℸ/3 = 10 at about 2 m_t (C running; P
the hour, CRY-NEW-179 to 182).** *Soften.*
- "Straight on the Mercator" says that one-loop running is linear in ln μ. That is textbook; it is a renaming.
- 1/α_s = 10 at 337 GeV is read off the measured running (CRY-NEW-180). It is not a check of ℸ/3. At the hinge the
  hour misses by 10σ (CRY-NEW-180). The weak's 1/30 falls at 208 GeV, so the two machine values sit at two different
  places of the modem, and nothing sets the second.
New wording: "A working assumption with no test yet (P, CRY-NEW-182): the strong coupling's machine value is
1/α_s = ℸ/3 = 10. In the measured one-loop running, which is linear in ln μ, it is reached at 337 GeV, not at the
hinge E_h (10σ off there), and α_W = 1/30 at 208 GeV (CRY-NEW-180)."

## B. The stack and the frame

**B1. Named time: ℸ = 30, ℶ = 4ℸ = 120, the hour; ℶ appears four ways and is the order of no element (X).**
*Stands with change.*
The 120 claim is Lean: CRY-888 (`Physics/Stack/OneTwentyNotAPeriod`). Change X to L and cite it. Known: 30 is E8's
Coxeter number (a different element, as the ledger already says elsewhere); 120 is the number of positive roots and the
sum of affine E8's squared marks.

**B2. Loop-back as a step along a chronon; the five-fold screen (aperiodic ten-fold pattern, golden cat map,
φ^(±2)); the 240 roots on the round screen; C, P, T as a -> -a, W -> W^-1, δ -> -δ; quantum walks on the bracket
(X/C, CRY-NEW-5 to 32).** *Stands with change.*
- The loop-back is CRY-NEW-2 (by hand). The affine duality is standard (Kac, Humphreys); the reading is ours, and the
  record says "needs second read".
- The cut-and-project and the inflation by φ through A4 are known: Elser and Sloane 1987; Baake, Kramer, Schlottmann
  and Zeidler 1990; Moody and Patera 1993; Baake and Grimm, *Aperiodic Order* (2013). Record 5 names some of these;
  the ledger names none.
- CPT is a reading on computed involutions (CRY-NEW-20, open_class lead).
- Record 5's six-dimensional window is withdrawn.
New wording: mark the loop-back and CPT as R, the screen as C with the published sources named, and the walks as a
computed lead (CRY-NEW-11, 13).

## C. Space-time and charge

**C1. Each of the four links carries its own stack over one E8 (R/C).** *Stands.*
CRY-NEW-104: the Cartan matrix of affine E8 holds exactly for each j. The four E8s are a reading of a body's vector
(record's open note). Cite CRY-NEW-104.

**C2. Q = (1/6) Σ<χ_i, a> + (1/2)<u_2, a> (X).** *Stands with change.*
CRY-NEW-64's open note: "The identity is the labelling written as pairs of roots ... What it adds is the reading." It
rests on the Lean day vector CRY-1676. The 3/8 that goes with it is the SU(5) value (Georgi and Glashow 1974;
Georgi, Quinn and Weinberg 1974).
New wording: "On all 240 roots the charge is five chronon pairs and the W pair, Q = ... (exact, CRY-NEW-64, on CRY-1676
in Lean). This is the labelling written as pairs of roots; the new part is the reading of light as chronon pairs."

**C3. The day's sum balances neutron decay; the electric sign from 1 - J; only the quarter turn conserves (X/C,
CRY-NEW-105 to 111).** *Stands with change.*
- Wrong records. The balance is CRY-NEW-100: f = -6Y on all 240 roots. It balances every Standard Model process
  because it is hypercharge.
- The sign is CRY-NEW-107 on Lean CRY-1238. Odd rank repelling like charges and even rank attracting them is the known
  spin-parity rule of exchange (vector against scalar and tensor; for example Zee, *QFT in a Nutshell* I.4 and I.5).
  The strength α is put in.
- The quarter turn (CRY-NEW-110) is the textbook fact that only an imaginary time keeps the norm.
- CRY-NEW-105 is a negative result about statistics, not support for this claim.
New wording: "The drift is hypercharge, f = -6Y, exactly, so the day's sum balances every process that keeps
hypercharge, neutron decay among them (CRY-NEW-100). On E12's four null links with Gram 1 - J, like sources repel at
odd rank and attract at even rank (Lean, CRY-1238; the known spin-parity rule of exchange); light is rank 1 (CRY-NEW-107;
its strength α put in). Of the complex times only the quarter turn keeps the total (CRY-NEW-110; unitarity)."

## D. Constants and masses

**D1. A table of constants in the construction's own units (C).** *Stands with change.*
No record is cited. The table (book, `the-constants/constants.tex`) mostly sets units (c = G = ħ = 1) and has rows that
read "open"; that is a convention, not a computation. Mark it "a table of conventions and readings", without C. Its
α row needs the A3 change; its Koide row needs Koide and Brannen named.

**D2. The electron as λ_12^-(2ℶ - 18), a lead at 0.43 per cent.** *Stands with change (lead).*
- Measured: N = 222.02, so the miss is about 0.42 to 0.43 per cent (CRY-NEW-59).
- The 240 (eight days) is put in. The choice of Planck mass moves N by 3.96 (h for ħ) or 6.95 (reduced).
- The same rule puts the muon and the tau at 222 as well (CRY-NEW-59), which is wrong. No count gives 41 or 53
  (CRY-NEW-60, 101).
- Add: "a count match with no look-elsewhere estimate; three conventions of the Planck mass and the choice of 240 make
  a hit within 0.02 of an integer a chance of order 10 per cent; the same rule fails for μ and τ."

**D3. E12's stretch as a ruler; the storeys past E13 (C).** *Stands with change.*
CRY-NEW-58 is right as computed. λ_10 = 1.17628 is Lehmer's number, and the λ_n rise towards the plastic number. Both
are known (McMullen 2002, Coxeter groups and Salem numbers). The book says so; the ledger should too.

**D4. The hand from E8's Z5 grading; the full and half turn; laws as asserts (X/C).** *Stands with change.*
- The sixteen as the parity of five occupied modes is the known Fock-space form of the SO(10) spinor (Mohapatra and
  Sakita 1980; Wilczek and Zee 1982). The Z5 grading of E8 by SU(5) x SU(5) is classical.
- R^4 = -1 is computed. Spin-statistics stays borrowed (CRY-NEW-33).
- Confinement is asserted at the builders, not forced (CRY-NEW-48 open: MAT-111).
- "Asserts" means checks, not derivations. Say so.

**D5. m_p/m_e = 1 in the machine; the 1836 is binding (X, CRY-NEW-178).** *Soften.*
- The equality is trivial: the electron root is the negative of the proton root, and r and -r have equal weight.
- "A proton is one root" is itself a reading. CRY-NEW-140 makes the proton a nesting of three quark roots.
- "The 1836 is binding" is the standard QCD picture (dimensional transmutation), as run 2391 notes. It is not derived
  here.
New wording: "In the machine the proton root and the electron root are mirror images, r and -r, so they carry the same
day weight (15); a root's weight is not its mass (CRY-NEW-178). That the proton's mass is binding is the standard QCD
picture; here no route yet gives 1836 (R)."

## E. Matter

**E1. The machine is exactly charge symmetric; through the screen the proton is one link (light), the neutron four (a
body) (X, CRY-NEW-184).** *Stands with change: withdraw the screen clause.*
- The first half stands, exact (run 2396 C1). Say why: the changer's reflection is a Weyl reflection and so an
  isometry, and with electron = -proton and neutrino = -neutron, linearity carries electrons to neutrinos. Exact
  charge symmetry is automatic, not a finding.
- The second half contradicts CRY-NEW-114 and 115. Both images, (0,0,0,-1) and (-1,-1,-1,1), are null. The screen's
  image of a root is its charge vector, and "the reading holds on charges and fails as a body reading of labels".
New wording: "The changer's reflection (a Weyl reflection, hence an isometry) carries the ten protons onto the ten
neutrons slot by slot, so pp and nn relations are equal: the pull is exactly charge symmetric, and through the screen p
and n differ only by T3 (CRY-NEW-184). Charge-symmetry breaking can come only from the down-up step."

**E2. The seesaws on ten slots close into SU(4); the day product gives the channels 54, 30, 30 ... (X, CRY-NEW-144 to
149).** *Soften.*
- The exact part: a linked deuteron and the W span 12 roots, an A3 (CRY-NEW-149).
- The record calls the Wigner reading "reading only". The A3's SU(2)_h "carries a nucleon to an antinucleon, so it is
  not spin on nucleons".
- The spin channels need CRY-2006's event of two put in. The sign of the exchange is fixed by unitarity by hand
  (CRY-NEW-148).
- The channels are 54 and 6 (b = 0), 42 and 18 (b = 1), 30 and 30 (b = 2); the mean is 30. "54, 30, 30" is ambiguous.
- CRY-NEW-144 is about electrons (with a slip) and does not belong in this range.
New wording: "A linked deuteron and the W root span exactly an A3 of roots (CRY-NEW-149), the shape of Wigner's SU(4)
(Wigner 1937), though its third SU(2) is not spin. With spin brought in through the event of two (CRY-2006, put in) and
the W layer, the day's s-wave pull is 54/6, 42/18, 30/30 w for slots disjoint, sharing a place, equal: SU(4) in the
mean, 30 w (CRY-NEW-148)."

**E3. The walk's scale is the day, κ = mc²/ℸ; the four lightest nuclei hang on one number w = κ/39.4 (s = 0.24); He-4
at +0.3 per cent, He-3 at +2.2 per cent (C, CRY-NEW-174 to 176, 181); the He-3 gap is the missing charge-symmetry
breaking (CRY-NEW-183).** *Soften; withdraw He-4 as a test.*
- κ = mc²/30 was chosen after the numbers. Run 2387 rescaled the Tjon line until it met the measured triton and
  helium-4 together, at κ = mc²/30.72, and then rounded to 30. CRY-NEW-174's open note: "readings formed after the
  numbers". The 24 used before (CRY-NEW-155, 156) was given up when helium-4 turned out unconverged (CRY-NEW-172, 173).
- x_d (that is, w) is fitted to the deuteron and s to the triton (CRY-NEW-175). So three numbers are fixed by three
  measured bindings, d, t and He-4, and "+0.3 per cent" is only the rounding of 30.72 to 30.
- Config lists `helium4_binding` among the measured reals put in. The ledger therefore lists He-4 both as an input
  (E8) and as an output (E3).
- The only output is He-3, at +2.2 per cent.
- s = 0.24 is the fit; config holds 1/4, and the sweep puts 1/4 at the 95 per cent edge (CRY-NEW-181).
- The He-3 gap: the model gives 0.607 MeV against 0.764 measured. CRY-NEW-183 says about 0.08 of the 0.157 is
  charge-symmetry breaking and the light is about 11 per cent short. The gap is half CSB and half the light, not the
  CSB alone.
- Known: the Tjon line (Tjon 1975). The Coulomb part and the CSB part of the H-3/He-3 difference (Friar, Gibson and
  others) are standard.
New wording: "On the raster walk with the day's pull, three numbers fix the light nuclei: the scale κ (read as mc²/ℸ
after the Tjon line was found to meet the measured triton and helium-4 at mc²/30.72), the pull's unit w = κ/39.4
(fitted to the deuteron) and the spin share s = 0.24 (fitted to the triton). Helium-3 is then the one output: +2.2 per
cent (CRY-NEW-174, 175). About half of its shortfall in the t - He-3 gap (0.607 against 0.764 MeV) is the
charge-symmetry breaking the machine does not have; the rest is the light, short by about 11 per cent (CRY-NEW-183)."

**E4. Closed units barely pull: 3/4 w a touching pair against 30.1 inside; two frozen deuterons 0; the pull saturates
(X, CRY-NEW-185).** *Stands with change.*
- The trace 9/2 - 6b is exact. The fold is Monte Carlo (C).
- Run 2397's F2 failed: there is no bond of frozen alphas at touching distance (+0.75 MeV), and carbon-12's
  attraction is not in the direct term.
- The exchange term is left out, and the record says that is "where the cross attraction lives". "Saturates" holds
  only for the direct term.
- The frozen-deuteron 0 is in run 2397's addendum, not in the record. Add it to CRY-NEW-185.
- Known: closed Wigner supermultiplets trace out the spin-isospin exchange (Wigner 1937).
New wording: "... in the direct term the machine's pull saturates; the exchange term between units, where any α-α
attraction must live, is not yet computed (CRY-NEW-185, run 2397)."

**E5. Helium-4 is the first deuteron crystal; spins 1, 0, 1, 0 (d, He-4, Li-6, Be-8); Li-7 spin 1/2 (with L = 1 the
measured 3/2-), the exact mirror of Be-7 (X, CRY-NEW-186, 187).** *Stands with change.*
- The spins and degeneracies are exact on the model.
- Name the known source: these are the ground supermultiplets of Wigner's SU(4) (Wigner 1937; Franzini and Radicati
  1963). CRY-NEW-186 itself says "a target hit to name".
- Lithium-6's isospin was not computed. In Wigner's limit (1,0) and (0,1) are degenerate, and the machine's spin
  split picks S = 1.
- No orbital motion: Li-7's 3/2 is reached only by putting in L = 1 and choosing J = L + S. Beryllium-8 is unbound in
  nature.
- The mirror equality is automatic (E1).
- "A deuteron is one root" and "the first deuteron crystal" are readings.
New wording: "... spins 1, 0, 1, 0 (exact on the model; Li-6's isospin not computed) and Li-7 spin 1/2, the spins of
Wigner's SU(4) ground supermultiplets reached from E8's nucleon roots (target hit; Wigner 1937). Li-7's 3/2⁻ needs L = 1,
not in the machine. Mirrors are equal by E1."

**E6. Helium-4 closes: a fifth nucleon gains 12.4 w against 91.6 for the fourth: the gap at mass five (X,
CRY-NEW-187).** *Stands with change.*
- The numbers are right: 91.57, 12.41, 50.53 w. They are numerical pulls (C); the spins are exact.
- In the model the fifth nucleon still gains, so helium-5 is bound before any kinetic cost, while in nature it is
  unbound (-0.73 MeV).
- Known: the mass-five gap as the closure of the s-shell, the [4] supermultiplet.
New wording: "... a fifth nucleon gains a seventh of what the fourth did (12.4 against 91.6 w), a drop and not yet an
unbinding (that needs the walk's kinetic cost); the closure is that of the s-shell's SU(4) quartet (known)."

**E7. The many-electron atom closed (C).** *Soften.*
"Closed" is not defined, and no record is cited. What the records hold:
- ground multiplicities for 95 of 102 elements, with the seven misses predicted before the comparison (CRY-NEW-119,
  120). This is the best empirical check in the matter chapter. Hund's first rule is put in, and the order comes from
  Thomas-Fermi thresholds (standard).
- Hartree-Fock limits H to Ar to 1 to 6 per cent (CRY-NEW-124).
- Dirac for gold (CRY-NEW-126).
- the Slater sign from the sixteen's modes through Jordan-Wigner (CRY-NEW-106).
All are standard many-body methods run on the net.
New wording: "The many-electron atom runs on standard methods (Thomas-Fermi order, Hartree-Fock exchange, Dirac) with
the swap sign from the sixteen's fermion modes (CRY-NEW-106). With Hund's first rule put in, it gives the ground
multiplicity of 95 of 102 elements, the seven misses named in advance (CRY-NEW-119, 120)."

**E8. The ledger: six measured reals remain.** *Withdraw as stated.*
The six are config's `measured_reals()`. The claims themselves use more:
- E_h solved from 137.036;
- the top mass, Δα_had and α_s(M_Z), as guides;
- the triton binding (for s = 0.24);
- m_n - m_p (CRY-NEW-177, 183);
- one lepton mass scale, plus Koide's phase 2/9;
- the Planck-mass convention (D2);
- α_W = 1/30 and κ's 30, both count matches chosen with the target in view;
- the hinge (5/8, 3/8);
- the raster unit.
Helium-4 is at once a "measured real" and a "+0.3 per cent" output (E3).
New wording: a full table of every number each claim uses, priced as measured, fitted, or count chosen after the
target, with the six of config as one column.

## Withdrawn on this branch

- Agree: 6π⁵ (CRY-NEW-165 withdrawn; known as Lenz 1951), the three colours in the neutron step (CRY-NEW-168, 171),
  the pull's unit through φ (CRY-NEW-177, failed), the fish-eye hierarchy (76, 77, 82), histories by level (74), the
  six-dimensional window (56's first pass).
- **Disagree: "the k = 0 mass table (CRY-NEW-168)".** CRY-NEW-168's open note and CRY-NEW-171 say "the k = 0 table
  (m_u = 0, m_d = m_e) stands". CRY-NEW-43 (m_d = m_e, the SU(5) relation) rests on it. Either a record withdraws it
  (none does), or it comes off this list.
- CRY-NEW-164 still has status `computed` and says 6π⁵ was "taken into config"; it should be marked superseded by 178.
- Missing from the list:
  - CRY-NEW-155 and 156 (κ = mc²/24, x_d = 7/8, "no measured pin, within 1.7 per cent"), superseded by 172 to 175.
    He-4 was not converged; at the converged box it is over-bound by about 5 per cent (CRY-NEW-172).
  - CRY-NEW-151's "loose spin-zero pair" against CRY-NEW-155's bound dineutron (a = +89 fm against -23.7).
  - The old-label constant c = 11√10/5 and the zero mode (CRY-NEW-90, 92, retired).
  - The body reading of CRY-NEW-114, corrected by CRY-NEW-115 (and contradicted by E1).
  - The two-doublet reading (CRY-NEW-44).
  - CRY-NEW-161's "the package's own" lepton places (Koide and Brannen).

---

## The five strongest claims, in order

1. **Modulation on one block (L, CRY-1854).** The tick's thirty bits are a steady part plus one part each for 2, 3
   and 5, with no mixed part, proved in Lean. It is exact, checked, and it is the modem's base.
2. **The deuteron crystal and the gap at five (CRY-NEW-186, 187).** No number is fitted. Exact spins 1, 0, 1, 0, 1/2
   for d, He-4, Li-6, Be-8 and Li-7 (t and He-3 1/2), and helium-4's closure, all from E8's nucleon roots and the
   day's pull. Lead with it as a target hit of Wigner's SU(4), with the source named.
3. **Closed units trace out (CRY-NEW-185, exact part).** The cross pull between closed units is 9/2 - 6b w, at most
   3/4 against 30 inside, and two frozen deuterons pull 0: direct-term saturation, exact.
4. **The electric sign from E12's four null links (Lean CRY-1238; CRY-NEW-107).** Gram 1 - J, a source's norm -3/4,
   like charges repel at rank 1, from the links alone. The sign is forced; the strength is not.
5. **Ground multiplicities of 95 of 102 atoms with the misses named in advance (CRY-NEW-119, 120).** This is the
   cleanest falsifiable check in the ledger, though on standard methods with Hund's rule put in. Runner-up: charge as
   five chronon pairs and the W with sin²θ_W = 3/8 (CRY-NEW-64 on Lean CRY-1676), exact but a restatement of the
   labels.

To be stated as leads, not results: α_em (A3), α_s (A6), the observer's depth (A2), the electron at 222 (D2), the light
nuclei in MeV (E3), m_p/m_e = 1 (D5).

## What a referee will ask for first

1. **One table of inputs per claim**: every measured, fitted or after-the-fact count (E8 above). Without it the
   α_em and nuclear claims cannot be judged.
2. **Look-elsewhere numbers for every count match.** CRY-NEW-164 does this for 6π⁵, but nothing does it for
   α_W = 1/30, κ = mc²/30 (30 out of 24, 30, 36, ...), 240 - 18, ℸ/3 or 32/35.
3. **A real prediction for the nuclei.** With κ, w and s fixed by d, t and He-4, give He-3, Li-6, Li-7 and Be-8 in MeV
   and the singlet scattering length -23.7 fm, before computing. The dineutron (bound at s = 1/4, CRY-NEW-155) must be
   reported at s = 0.24 and κ = mc²/ℸ.
4. **The Pauli or slot dispute** (CRY-NEW-171 item 2: 30.524 against 30.000 a pair) is still open. Every number in E3
   to E6 depends on whether a slot is an internal label.
5. **What E8 adds over Wigner.** Any SU(4)-symmetric pairing force gives the same ground spins. Say what the roots fix
   beyond that: the 54/30 split and the slots.
6. **Sources for the measured values.** Several records use values "from memory" (CRY-NEW-158, 160, 162: 127.951,
   0.0276, the lepton shares). Cite the PDG with nodes, and state the scheme (MS-bar or on-shell) for 1/128.
7. **Dependence on the reflection order and the frame.** Many C and X results are computed in the standard order only
   (CRY-NEW-5, 9, 12, 94: y0 ranges over ±0.455 across the 2048 orientations). Say which results are order-free.
8. **Lean for the exact nuclear spins.** They are finite exact diagonalisations of integer matrices; the spins and
   degeneracies of CRY-NEW-186 and 187 could go to Lean with little cost.
9. **The exchange term between helium-4 units** before any claim about carbon-12 or saturation beyond the direct term.
