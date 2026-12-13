# Hostile read: CRY-NEW-148 to CRY-NEW-168 (runs 2364 to 2382)

Worktree ~/dev/physics-cloud, branch cloud. Records at registry/results/crystal.jsonl lines 2216 to 2236. I edited no
repository file. My check scripts are in /private/tmp/claude-501/s/171090059795/scratchpad/ (pauli.py,
pauli_effect.py, conv.py).

Labels: (a) claim stronger than the computation; (b) choice made after seeing the target and not flagged;
(c) circular; (d) slip that I verified; (e) free choices behind the headline number.

---

## The five most serious problems, ranked

### 1. CRY-NEW-168: the neutron step multiplies one quark's step by three colours, and the mode used is the heaviest one (d, b, a)

`particles/hadrons.py:85-92` (`neutron_proton_step`) computes `colours * electron - light`, with colours = 3.

- **Logic slip.** A proton becomes a neutron when one u quark becomes a d quark. The other two quarks and the colour
  singlet do not change. In the model's own table, m_d = m_e and m_u = 0 in mode k = 0, so the quark part is
  Δ_q = m_d − m_u = m_e = 0.511 MeV, not 3 m_e. On the record's own terms that gives
  m_n − m_p = 0.511 − 0.269 = 0.242 MeV, against 1.293 measured (−81 per cent).
- **Post hoc.** The factor 3 was formed after the split gave 3.06 m_e. The lab notes say so (run2382/lab_notes.md:
  "formed after seeing 3.06; not a prediction"), and so does the docstring. Even so, the title says "The down-up step
  is in the machine" and quotes 1.264 MeV as a reading "on the structure".
- **The mode does not match the electron.** I reran `masses_by_mode` under H_d and H_u. The e|L singular values are
  - 47.434 at k = 0,
  - 46.165 at k = ±2,
  - 10.898 at k = ±1.

  So k = 0 carries the largest value, and the spectrum has no 1 : 207 : 3477 hierarchy. Nothing ties the k = 0 entry
  to the physical electron of 0.511 MeV. Only the equality of the e and d entries is computed; putting in 0.511 MeV
  for that entry is a reading. The record does not flag that the k = 0 mode was picked because it is the only mode
  where u and d differ.
- **Fragile agreement.** From memory (lattice QCD+QED, BMW 2015): the quark part is about +2.5 MeV and the
  electromagnetic part about −1.0 MeV. The record has 1.53 and −0.27. Each piece is off by a factor of 2 to 4, and the
  two errors cancel to 2.3 per cent.
- **Unfalsifiable by rule.** The remaining 2.3 per cent is excused because "the modem is not applied". By that rule an
  agreement counts and a miss is waived.
- **(e) Free choices: 7.** N_c as a multiplier; the k = 0 mode; m_d = m_e read as the physical m_e; quark roots read as
  raster places; u = 6 ħ/(mc); m_e = m_p/(6π⁵); point-charge pair energies only.

### 2. Pauli slip in `seesaws.ground_pull` (A = 3, 4) carries the light-nuclei headline (d, a)

`matter/seesaws.py:201-221` takes the lowest eigenvalue over the whole spin-isospin space of a fixed T3. It never
imposes antisymmetry.

`few_body.ground` returns a spatially symmetric ground state: the matrix is stoquastic and symmetric under
permutations. Pauli therefore needs the spin-isospin part to be totally antisymmetric.

My check (pauli.py):

| A | pull, package (w) | antisymmetric weight of that state | pull, restricted to the allowed space (w) |
|---|---|---|---|
| 2 | 54 and 18 | 1 | 54 and 18 (unchanged) |
| 3 | 30.524 | 0.983 | 30.000 |
| 4 | 30.524 | 0.983 | 30.000 |

The allowed value is the exact SU(4) mean. CRY-NEW-153's own algebra implies the same:
H = −30 + 6(b − 2)(1 + s·s′), and on an SU(4)-antisymmetric state ⟨1 + s·s′⟩ = 0.

Effect at x_d = 7/8, κ = mc²/24, balls (50, 12), light at first order (pauli_effect.py):

| Nucleus | Package | Pauli-allowed |
|---|---|---|
| Triton | 8.334 MeV (−1.7%) | 8.122 MeV (−4.2%) |
| He-3 | 7.688 MeV (−0.4%) | 7.477 MeV (−3.1%) |
| He-4 | 28.65 MeV (+1.2%) | 28.07 MeV (−0.8%) |

So the claim of CRY-NEW-156 ("within 1.7 per cent") and of CRY-NEW-155 ("within 2.5 per cent") does not survive the
correction. Records 151, 152, 154 and 157 inherit the same 30.524 (through `pull_per_pair` and config
`nucleon_spin_split`). Refitting s on t/d would absorb part of it, but that is one more fit.

### 3. The light nuclei: "no measured pin" is circular; few predictions are independent; balls not shown converged (c, b, a)

**Where x_d came from.** It was tuned on measured numbers three times, then rounded:
- run 2363 (CRY-NEW-147) fitted x_t = 0.879 to t/d = 3.81 and He-4/d = 12.72 together;
- run 2367 kept 0.88 "by the deuteron near threshold";
- run 2371 interpolated 0.877 to B_d = 2.2246;
- 7/8 was then chosen because 0.877 "lies 0.2 per cent from it" (run2371/lab_notes.md, round 2).

**Where u came from.** u = 6 ħ/(mc) is the rounding of 6.03, which was read off B_d (run 2368).

**Where s came from.** s = 1/4 was chosen by t/d (CRY-NEW-151). The pull ratio it gives (30.13/36 = 0.837) is the
0.84 that run 2363 had already fitted to t/d and He-4/d. So the statement in CRY-NEW-151 that "He-4/d and the loose
spin-zero pair follow" is circular for He-4/d.

**CRY-NEW-155.** Its title says "without the deuteron's pin", but it quotes the deuteron at 2.23 for
x_d = 0.877 = the B_d interpolation (run2371/lab_notes.md: "x_d = 0.877 for B_d"). The pin was moved, not removed.

**a_t is not independent of B_d.** By low-energy universality, ħc/√(m B_d) = 4.32 fm, and with a range near the
neighbour distance (1.78 fm) this gives a_t ≈ 5.4 fm in any short-range model.

**He-3 against the triton** is first-order Coulomb with measured α. The split is 0.655 MeV against 0.764 measured,
14 per cent short. The 7.700 against 7.718 quoted in CRY-NEW-152 holds only because the triton is under-bound by
0.13 MeV. Quoting the He-3 number alone in the title is a cherry-pick.

**What is left.** In effect, He-4 is the one independent number.

**He-4 is not shown converged.** Binding without light, x_3 = 0.875 × 30.131/36 (conv.py):

| Ball R2 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|
| He-4 binding (MeV) | 25.45 | 27.52 | 29.12 | 29.38 |

The small last step is a shell effect: the shell at 12 has 8 points, the next one (14) has 48, and it was not tried.
The triton moves 8.150 → 8.334 → 8.368 MeV at R2 = 32, 50, 72 (+0.4 per cent past the ball used).

**Stale claims.**
- The CRY-NEW-151 title still says "a loose spin-zero pair" with x_c = 0.707.
- Config `nucleon_spin_split` (config.py:357) still says "spin-zero pair loose".
- Run 2370 / CRY-NEW-154 showed the open threshold is 0.650, so at s = 1/4 the dineutron is bound (a = +89 fm against
  −23.7 fm). That is a qualitative miss on a two-body observable, and it sits beside a "within 2 per cent" headline.
  CRY-NEW-151 was not corrected.

**(e) Free choices behind "within 1.7 per cent": 3 tuned numbers, at least 5 structural choices.**
- Tuned: x_d, s, u.
- Structural: the linear mixing form 30(1 − s) + s·ground; a contact pull on nearest neighbours only; the Wigner
  limit; the balls (400, 50, 12); nucleon mass 938.92 MeV; plus the Pauli-violating 30.524.

### 4. The α_em chain (CRY-NEW-157 to 163): a solved-for 1/30, a tautological "cancellation", mixed schemes, a fitted scale (b, c, d, a)

**α_W = 1/30 is solved from the target.** 1/(128 × 15/64) = 1/30 exactly. It is the one free integer, chosen after
seeing that αω = 15/64 must give 1/128.

**The two 1.4 per cent misses do not "cancel" by chance.** CRY-NEW-157's open asks "why the two 1.4 per cent misses
cancel". But the measured α_W(M_Z) = 1/29.585 is defined as α_em/sin²θ_W, from the same two measured numbers. Given
that 15/64 × 1/30 is close to α_em, the misses must be equal and opposite. That is an identity, not an open question.
- Wording slip: the statement says both are off "in the same direction". In value they are opposite: sin² is +1.36%
  too high and α_W is −1.38% too low.

**The scheme changes between records.**
- CRY-NEW-157 and 158 match 128 to the MS-bar value 127.951 at M_Z. Run 2373's own caveat: on-shell it is 128.95,
  0.7 per cent off.
- CRY-NEW-160 to 163 instead place the 128 by on-shell running at 179 to 185 GeV.
- So the same "machine's 1/128" is attached to M_Z in one scheme and to 185 GeV in another. CRY-NEW-159's title
  ("the machine holds α_em = 1/128 exactly") overclaims.

**The total is reached by construction (CRY-NEW-163).** E_h = 197 m_N is fitted so that the total gives 137.036. The
screening prefactor uses the measured α(0) (`screening.pair_screening`, argument alpha0). "The route can reach 137.036"
is therefore true for any target. Only E_h would be a prediction, and it has no reading. The split in CRY-NEW-161
("leptons give 4.734") depends on that fitted scale and on the data value 0.0276.

**The quark place m_N/3 (CRY-NEW-162) is a 2 per cent coincidence in a logarithm, and it rests on a choice.**
- V1 leaves out the 1 + α_s/π factor that the same run applies in V2 (run2376/out.txt).
- I recomputed V1 with the factor: the place is 366 MeV = 0.39 m_N, not 307.
- With plain V1 and Δα_had from 0.0275 to 0.02783 (published evaluations vary; from memory), the place runs from 312
  to 295 MeV.
- Also, c and b quarks "screening from 307 MeV" is not physics. The one place is a fit parameter that absorbs the
  hadronic integral.

**Koide at δ = 2/9 (CRY-NEW-161)** is a published empirical value of the Koide phase (Brannen). Calling the lepton
places "the package's own" needs that source and the remark that 2/9 was matched to it, not derived.

**(e) Free choices.**
- α_em(M_Z) = 1/128: 3 (α_W = 1/30, sin²θ_W read as αω, the MS-bar scheme).
- 1/α(0): 5 (E_h, the quark place m_N/3, leaving out the QCD factor, the value of Δα_had, δ = 2/9), plus the measured
  m_t and α(0).

### 5. The numerology (CRY-NEW-164, 165) was promoted into config and then counted as structure (b, a, d)

**6π⁵.** It is Lenz's 1951 coincidence, and it was already in config when the alphabet was "declared before any
target" (run2378/lab_notes.md, "Searched first").
- The quoted chance, 1.7 per cent, uses a tolerance equal to the hit's own error and a size cut equal to the hit's own
  size.
- With the declared size limit 8, `numbers.chance(1836.15267, 1.9e-5, 8)` = 0.23.
- There is no trials factor across the four targets of run 2378 or the earlier hunts (CRY-NEW-23, CRY-NEW-35,
  CRY-1882).

**The ball grammar (CRY-NEW-165)** was built after the hit (the run admits this).
- B2 ("no other ratio is a ball") has almost no power: per-target chance of any hit is 0.07 per cent (n), 0.35 (μ)
  and 0.26 (τ).
- W, Z and H cannot be hit at all: the grammar's largest value is 26,529 (`ball_table`), while W/m_e = 157,294.
- So "the ten-ball is the proton's alone" is mostly built into the test. The reading "(5 + 1) π⁵, one π per place of
  the ring of five" is post hoc.

**Downstream.** Config `mass_ratio_mp_me` was then set to 6π⁵, replacing the measured value (config.py:119-121), and
the hydrogen and two-body tests were repinned. CRY-NEW-168 then lists "m_e from 6π⁵" among "every piece is the
structure's". A 1-in-60 count match, with no mechanism, has turned into an input.

---

## Record by record

**CRY-NEW-148 (run 2364)**
- (a) "SU(4) … exactly on one slot": b = 2 (two nucleons on the same slot) is excluded by the model's own ground
  states (`ground_pull` takes distinct slots). The exact case is not one the nuclei use.
- (b) The exchange sign is set by hand (flagged).
- (d) The A = 3, 4 value "30.52 a pair" is the Pauli-violating value; the allowed value is 30.000 (problem 2).
- (e) Exchange coefficient 15/2 (taken from the diagonal term), sign by hand, the static all-neighbours frame.

**CRY-NEW-149 (run 2365)**
- (a) Correct but generic: any three roots in an A3 chain span the 12 roots of A3.
- The link to Wigner's SU(4) is a reading, and the record itself says SU(2)_h maps nucleons to antinucleons, so it is
  not spin.
- (e) Which slots form the "linked deuteron".

**CRY-NEW-150 (run 2366)**
- (a, b) The title "The seesaws' SU(4) taken as exact" equates the root A3 of CRY-NEW-149 with Wigner's spin-isospin
  SU(4). CRY-NEW-149 says it is not spin. The computation is only a spin- and isospin-blind central pull.
- x is chosen by t/d (flagged).
- (e) 2: x, and the equal-pull assumption.

**CRY-NEW-151 (run 2367)**
- (c) x_d = 0.88 comes from run 2363's fit to t/d and He-4/d together. "He-4/d follows" is circular.
- (d) The title's "loose spin-zero pair" was judged against a finite ball's threshold (0.707). The open threshold is
  0.650, so the pair is bound. The record was not corrected; config.py:357 repeats the stale claim.
- (d) Uses the Pauli-violating 30.524 (it gives "30.13 w").
- (e) 2 tuned (s, x_d), plus the mixing form.

**CRY-NEW-152 (run 2368)**
- (a) The title highlights He-3 7.700 against 7.718. The Coulomb split is 0.655 against 0.764 (−14 per cent).
- (c) κ and u come from measured B_d ("comes out 1.267 fm" means it was fitted). "With no new number" is true only
  because B_d and α are taken as given.
- Limits: the ball R2 = 8 for He-4 (tight); first order only.
- (e) s, x_d, B_d pin.

**CRY-NEW-153 (run 2369)**
- Algebra checked: with P_σP_τ = −1, H = −30 + 12(b − 2)P_σ. It holds.
- (a) "The quarter sits on the spin factor" restates s; it explains nothing.
- Its own formula gives ⟨1 + s·s′⟩ = 0 on SU(4)-antisymmetric states, i.e. a pull of exactly 30 for A = 3, 4. That
  contradicts the 30.524 the package uses.

**CRY-NEW-154 (run 2370)**
- The record reports its slip honestly.
- (c) a_t = 5.45 against 5.42 is close to guaranteed once B_d is near right (universality).
- s = 0.310 is fitted to a_s (flagged).
- The under-binding is quoted from a Pauli-violating triton and He-4 pull. The corrected value (30) at s = 0.31 would
  be smaller still, so the "triton problem" size changes.
- (e) x_d, s.

**CRY-NEW-155 (run 2371)**
- (c) "Without the deuteron's pin", yet x_d = 0.877 is interpolated to B_d, and the deuteron's 2.23 is the pin.
- (b) u = 6 is rounded from 6.03, which was read from B_d (flagged as a count match).
- (d) Pauli slip; He-4 ball not shown converged; the triton still moves +0.4 per cent from R2 = 50 to 72.
- (e) 3 tuned (u, x_d, s).

**CRY-NEW-156 (run 2371, round 2)**
- (a, b, c) "No measured pin": 7/8 was chosen after 0.877, which came from the B_d pin, which in turn sits on run
  2363's fit.
- (d) With the Pauli-allowed pull the five numbers are no longer within 1.7 per cent: triton −4.2, He-3 −3.1
  (problem 2).
- (e) 3 tuned, at least 5 structural.

**CRY-NEW-157 (run 2372)**
- (d) "Both factors 1.4 per cent off in the same direction": they are opposite in value.
- (c) Their cancelling is an identity, because measured α_W = α_em/sin²θ_W.
- (b) 1/30 is solved from 1/128.
- The fit for α_em from the nuclei runs to a negative α_em (an honest failure). It also inherits the Pauli slip.
- (e) α_W, sin² = αω, the scheme.

**CRY-NEW-158 (run 2373)**
- The algebra is correct: 120/(1 − u²) gives 128, 135 and 960/7.
- (a) "Measured 127.951" without a scheme in the record. Only the lab notes carry the on-shell caveat (128.95,
  0.7 per cent off).
- Predictions M1 and M2 failed and are reported.
- The reading of the running as "a slide of the shares" adds nothing beyond reparametrising α(E).

**CRY-NEW-159**
- (a) The title "the machine holds α_em = 1/128 exactly" is stated as fact. It is a count match with a solved-for 1/30.
- "137 = 128 + 9, nine the reflections" is flagged as a shape. Keep it out of any result.

**CRY-NEW-160 (run 2374)**
- Standard QED, correctly coded; the test checks 128.956 at M_Z.
- S2 "held by construction" (flagged).
- The record honestly says the scale depends on the scheme. Records 157 and 158 should carry the same caveat.

**CRY-NEW-161 (run 2375)**
- (a) "The package's own": δ = 2/9 is a published empirical Koide phase; the source is not cited.
- (c) The split "leptons 4.734" depends on the energy where 1/α = 128, which is computed with measured α(0) and the
  data value for Δα_had.
- The sum Q² = 16/3 per family is correct (a standard count).

**CRY-NEW-162 (run 2376)**
- (b) It leaves out 1 + α_s/π in V1 while using it in V2 of the same run. With the factor the place is 366 MeV
  (0.39 m_N).
- (b) Δα_had 0.0276 "from memory"; across 0.0275 to 0.0278 the place moves from 312 to 295 MeV, so "m_N/3" within
  0.4 per cent is not distinguishable from many round numbers.
- (a) "The binding missed is confinement, its scale a third of the nucleon" is a reading.
- (e) 3: the V1 grouping, no QCD factor, the Δα_had value.

**CRY-NEW-163 (run 2377)**
- (c) E_h is fitted to 137.036, so "can reach 137.036 to about 1e-4" holds for any target.
- The budget estimate is sensible.
- "It cannot fix m_p/m_e" is correct and honest.
- (e) E_h, the quark place, the QCD-factor choice, δ, plus the measured m_t.

**CRY-NEW-164 (run 2378)**
- (b) The tolerance is set at the hit's own error and the size at the hit's own size. At the declared size limit 8 the
  chance is 0.23.
- There is no trials correction across targets and earlier hunts.
- (a) Promoting 6π⁵ into config turns a guide into an input.
- Also in this commit: a fix to the Lanczos degenerate-state solver. It is good, but it is mixed into a numerology
  commit.

**CRY-NEW-165 (run 2379)**
- (b) The grammar was built after the hit (admitted).
- (d) W, Z and H lie above the grammar's largest value (26,529): "no ball hit" is guaranteed.
- For the other ratios the power is below 0.4 per cent per target.
- (a) The title "The ten-ball is the proton's alone" is unearned.

**CRY-NEW-166 (run 2380)**
- The alphabet tests are honest (all at chance).
- The light part uses one raster step, chosen; this is flagged.
- (b) "Near m_N/600" lies outside the alphabet and was not counted (flagged).

**CRY-NEW-167 (run 2381)**
- (d) Checked: the products ⟨a, b⟩ are 1 for like quarks and 0 for unlike quarks, the same for every colour
  assignment. The sums 0.09205 and −0.14365 and their difference 1/(3√2) are correct.
- (a) "Forced by the roots rather than chosen" overclaims. Reading root-space distance as physical distance on the
  nuclear raster, in units u = 1.26 fm, is a choice. It puts like quarks 1.78 fm apart, more than twice the proton's
  charge radius.
- The result, 0.27 MeV, is a third to a quarter of standard estimates (flagged, from memory).
- (e) The roots-as-places map, u, point charges.

**CRY-NEW-168 (run 2382):** see problem 1.

---

## Reproducibility (all runs)

Runs 2365, 2366, 2368, 2369, 2373 and 2375 to 2382 keep only `out.txt` and lab notes. There is no driver script, so
the measured inputs passed in (M_Z, Δα_had, masses, the light-nuclei ball sizes) are recorded only in prose. Some are
reproduced in tests (test_modem: 0.0276 → 307 MeV; test_particles: the neutron step), but most of the tables in the
records cannot be regenerated from their run folders.

## Verified as correct
- The channel table (54/6, 42/18, 30/30).
- The A3 closure.
- The hop's slow limit κ = 3ħ²/(2mu²), and κ = mc²/24 at u = 6 ħ/(mc).
- The one-loop vacuum polarization formula and its values at M_Z.
- The Koide lepton logarithms (5.3316, 2.8225).
- 120/(1 − u²) giving 128, 135 and 960/7.
- The root inner products of the nucleons' quarks.
- The deuteron is converged in the ball (2.1882, 2.1957, 2.1958 MeV at R2 = 162, 400, 900).
