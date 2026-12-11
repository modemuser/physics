import Mathlib
import Physics.E8.Basic

/-!
# The ledger of put-ins

**Records:** none
**Shows:**
- Explicit named `Prop` definitions (`abbrev` and `structure`) for every put-in that enters
  theorems as a hypothesis, grouped into `Prescribed`, `Borrowed`, `Chosen`, and
  `Fixed by observation` (`OneSharedI`).
- A `Readings, not hypotheses` ledger section recording every non-hypothesis reading, naming,
  observation, and archived top-down assumption alongside its registry identifier.
**Does not show:**
- Does not derive any put-in from the count of ticks and bits, nor introduce any `axiom`; each
  `Without it:` line stays `(open)` until probed (except `OneSharedI`, filled from `CRY-2092` and `CRY-2094`).
**Rests on:** none (mathematics only)
-/

namespace Physics.PutIns

/-! ## 1. Prescribed (what the walk and construction prescribe) -/

/-- Record(s): `BOT-088`, `CRY-001`.
Empty ticks `α` and bit-carrying ticks `ω` are shares of one whole, adding to `1`.
Kind: prescribed.
Without it: (open) -/
abbrev ShareBudget {K : Type*} [Add K] [One K] (α ω : K) : Prop :=
  α + ω = 1

/-- Record(s): `BOT-091`, `CRY-001`.
Counts are never negative, so empty and bit shares satisfy `0 ≤ α`, `0 ≤ ω`, and `α + ω = 1`.
Kind: prescribed.
Without it: (open) -/
abbrev CountsNonNegative (α ω : ℝ) : Prop :=
  0 ≤ α ∧ 0 ≤ ω ∧ α + ω = 1

/-- Record(s): `CRY-001`, `CRY-1583`.
Strictly positive empty and bit shares summing to `1` away from the `α = 0` or `ω = 0` limits.
Kind: prescribed.
Without it: (open) -/
abbrev PositiveShares (α ω : ℝ) : Prop :=
  0 < α ∧ 0 < ω ∧ α + ω = 1

/-- Record(s): `CRY-640`, `CRY-1583`.
The clock on a hop runs at the ratio `N = α / ω` of empty ticks to bit-carrying ticks.
Kind: prescribed.
Without it: (open) -/
abbrev ClockRule (α ω N : ℝ) : Prop :=
  N = α / ω

/-- Record(s): `CRY-640`, `CRY-1583`, `STA-005`, `STA-006`.
The ruler factor on a link is `ψ = 2 * ω` (so `ψ^2 = (2 * ω)^2` pairs of bits per link).
Kind: prescribed.
Without it: (open) -/
abbrev RulerRule (ω ψ : ℝ) : Prop :=
  ψ = 2 * ω

/-- Record(s): `CRY-640`, `CRY-1583`.
The two working rules of gravity together: clock `N = α / ω` and ruler `ψ = 2 * ω`.
Kind: prescribed.
Without it: (open) -/
abbrev ClockAndRulerRules (α ω N ψ : ℝ) : Prop :=
  N = α / ω ∧ ψ = 2 * ω

/-- Record(s): `CRY-775`.
Around a steady source with excess `U`, the tick and bit shares are `α = (1 - U / 2) / 2` and
`ω = (1 + U / 2) / 2`.
Kind: prescribed.
Without it: (open) -/
abbrev HarmonicShares (U α ω : ℝ) : Prop :=
  α = (1 - U / 2) / 2 ∧ ω = (1 + U / 2) / 2

/-- Record(s): `CRY-775`.
The excess around a single body at rest takes the radial harmonic profile `U = M / r`.
Kind: prescribed.
Without it: (open) -/
abbrev RadialHarmonicExcess (M r U : ℝ) : Prop :=
  U = M / r

/-- Record(s): `CRY-776`.
A body moves by Hamilton's equations for `H = N * √(m^2 + p^2 / ψ^4)` built from the shares.
Kind: prescribed.
Without it: (open) -/
abbrev HamiltonianMotion (N ψ m p H : ℝ) : Prop :=
  H = N * Real.sqrt (m ^ 2 + p ^ 2 / ψ ^ 4)

/-- Record(s): `CRY-776`, `CRY-640`.
Light follows rays of coordinate speed `C = N / ψ^2` (refractive index `1 / C`).
Kind: prescribed.
Without it: (open) -/
abbrev RaySpeedRule (N ψ C : ℝ) : Prop :=
  C = N / ψ ^ 2

/-- Record(s): `CRY-778`.
A light pair leaves its source in the maximally entangled real state `(e₀ ⊗ f₀ + e₁ ⊗ f₁) / √2`.
Kind: prescribed.
Without it: (open) -/
abbrev LightPairSourceState {n : Type*} [Fintype n]
    (e f : Fin 2 → n → ℝ) (ψ : n → n → ℝ) : Prop :=
  ∀ p q, ψ p q = (Real.sqrt 2)⁻¹ * (e 0 p * f 0 q + e 1 p * f 1 q)

/-- Record(s): `CRY-778`, `CRY-857`.
A light pair leaves its source in the complex maximally entangled state `(k₁₀ ⊗ k₂₀ + k₁₁ ⊗ k₂₁) / √2`.
Kind: prescribed.
Without it: (open) -/
abbrev LightPairSourceStateC {n : Type*} [Fintype n]
    (k1_0 k1_1 k2_0 k2_1 : n → ℂ) (ψ : n → n → ℂ) : Prop :=
  ∀ p q, ψ p q = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (k1_0 p * k2_0 q + k1_1 p * k2_1 q)

/-- Record(s): `CRY-779`.
In a gravitational field, a body's mass meeting acts only at advancing events at the clock rate
`N = α / ω`, so the rest phase advances at `μ * N` per tick.
Kind: prescribed.
Without it: (open) -/
abbrev BodyMeetingAtClockRate (μ N ω_eff : ℝ) : Prop :=
  ω_eff = μ * N

/-- Record(s): `CRY-814`.
Each link carries an odd phase angle `θ(rev l) = -θ(l)` acting as the carrier of charge's field.
Kind: prescribed.
Without it: (open) -/
abbrev LinkGaugeAngle {L : Type*} (rev : L → L) (θ : L → ℝ) : Prop :=
  ∀ l, θ (rev l) = -θ l

/-- Record(s): `CRY-857`, `CRY-2092`, `CRY-2094`.
One shared imaginary unit `i` for all walkers: independent pairs combine over `ℂ` and the left
and right quarter turns of time `J_L` and `J_R` both act as multiplication by `Complex.I`.
Kind: fixed by observation (against real quantum theory).
Without it: independent pairs combine over the reals, i.e. real quantum theory across sources,
capped at 7.6605 in Renou et al.'s network test, while Chen et al. (2022) measured 8.09(1); so it is
fixed against real quantum theory with the real tensor product. Inside one pair, CHSH 2√2 (with one
i per pair), Born and Dirac's dispersion survive; Born's derivation fails across sectors. Not yet
treated: the tick's own i (CRY-2094). -/
abbrev OneSharedI {n : Type*} [Fintype n]
    (JL JR : Matrix n n ℂ) (ψ : n → n → ℂ) : Prop :=
  (∀ p q, ∑ p', JL p p' * ψ p' q = Complex.I * ψ p q) ∧
  (∀ p q, ∑ q', JR q q' * ψ p q' = Complex.I * ψ p q)

/-- Record(s): `CRY-1701`.
A body at rest does not read or receive acceleration from its own self-field at its position.
Kind: prescribed.
Without it: (open) -/
abbrev BodySelfFieldExcluded {V : Type*} (selfField : V → ℝ) (x : V) : Prop :=
  selfField x = 0

/-- Record(s): `BOT-090`, `BOT-006`.
The event of two done twice gives back what went in (`S * S = 1`).
Kind: prescribed.
Without it: (open) -/
abbrev EventOfTwoInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : Prop :=
  S * S = 1

/-- Record(s): `CRY-780`, `CRY-419`.
Along one coordinate line, the walk's dispersion relates frequency `ω`, mass `m`, and momentum `q`
by `cos ω = cos m * cos q`.
Kind: prescribed.
Without it: (open) -/
abbrev WalkDispersion1D (m q ω : ℝ) : Prop :=
  Real.cos ω = Real.cos m * Real.cos q

/-- Record(s): `CRY-780`, `CRY-419`.
In three dimensions on the four null links, the walk frequency `ω` solves `cos ω = F`.
Kind: prescribed.
Without it: (open) -/
abbrev WalkDispersion3D (F ω : ℝ) : Prop :=
  Real.cos ω = F

/-- Record(s): `CRY-780`, `CRY-419`.
On one coordinate line, the walk's group velocity is `v = cos m * sin q / sin ω`.
Kind: prescribed.
Without it: (open) -/
abbrev WalkGroupSpeed1D (m q ω v : ℝ) : Prop :=
  v = Real.cos m * Real.sin q / Real.sin ω

/-! ## 2. Borrowed (taken from known physics) -/

/-- Record(s): `CRY-777`, `CRY-419`, `CRY-2041`.
Born's rule at a reading: the chance of an outcome projector `P` on state `ψ` is `⟨ψ, P ψ⟩`.
Kind: borrowed.
Without it: (open) -/
abbrev BornRule {n : Type*} [Fintype n]
    (ψ : n → ℂ) (P : Matrix n n ℂ) (prob : ℂ) : Prop :=
  prob = ∑ i, star (ψ i) * (Matrix.mulVec P ψ) i

/-- Record(s): `CRY-2030`, `CRY-2041`.
A chance is a non-negative additive function on `[0, 1]` normalised to `g(0) = 0`, `g(1) = 1`.
Kind: borrowed.
Without it: (open) -/
abbrev ChanceFunctionOfState (g : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x) ∧
  g 0 = 0 ∧
  g 1 = 1 ∧
  ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g (x + y) = g x + g y

/-- Record(s): `CRY-2030`, `CRY-2039`, `CRY-2041`.
The real embedding of `ℚ(√2, √5)` fixes the positive signs `√2 > 0` and `√5 > 0` from the
observer's angles (`cos 45° > 0`, `cos 72° > 0`).
Kind: borrowed.
Without it: (open) -/
abbrev RealEmbeddingSigns (s2 s5 : ℝ) : Prop :=
  s2 ^ 2 = 2 ∧ 0 < s2 ∧ s5 ^ 2 = 5 ∧ 0 < s5

/-- Record(s): `CRY-813`.
Thermal equilibrium in a static field means local and far temperatures satisfy `T_loc * N = T_inf`
(Tolman's condition).
Kind: borrowed.
Without it: (open) -/
abbrev TolmanThermalEquilibrium (T_loc N T_inf : ℝ) : Prop :=
  T_loc * N = T_inf

/-- Record(s): `CRY-205`, `CRY-1243`.
The left-handed convention: all members of one generation in the sixteen are written as
left-handed states, with right-handed states entered as their conjugates.
Kind: borrowed.
Without it: (open) -/
abbrev LeftHandedSixteenConvention {α : Type*} (isLeft : α → Prop) (x : α) : Prop :=
  isLeft x

/-- Record(s): `CRY-206`.
A gauge charge's tree-level coupling strength satisfies `g_i^2 * ||h_i||^2 = const` in the
unifying Cartan form.
Kind: borrowed.
Without it: (open) -/
abbrev UnifyingFormCouplingNorm (g1 g2 n1 n2 : ℝ) : Prop :=
  g1 ^ 2 * n1 = g2 ^ 2 * n2

/-- Record(s): `CRY-438`.
Free mass parameter `m ≥ 0` and coupling strength `g` left unfixed by the algebraic structure.
Kind: borrowed.
Without it: (open) -/
structure FreeMassAndCoupling where
  m : ℝ
  g : ℝ
  hm : 0 ≤ m

/-! ## 3. Chosen (explicit structural choices) -/

/-- Record(s): `CRY-708`, `BOT-126`.
The lepton phase is set to `δ = 2 / 9` (read as the family-step share product `(2 / 3) * (1 / 3)`).
Kind: chosen.
Without it: (open) -/
abbrev LeptonPhaseTwoNinths (δ : ℝ) : Prop :=
  δ = 2 / 9

/-- Record(s): `CRY-993`.
The chosen order of the nine simple reflections of affine `E8` (where the hub node precedes all
its neighbours).
Kind: chosen.
Without it: (open) -/
abbrev NineReflectionsOrder (ord : List ℕ) : Prop :=
  ord.length = 9 ∧ ord.Nodup ∧ ∀ k ∈ ord, k < 9

/-- Record(s): `CRY-1581`.
Selecting one consecutive turn (`C4` or `C4⁻¹`) from the six order-`4` elements of `W(A3)`.
Kind: chosen.
Without it: (open) -/
abbrev TurnOfFourChoice {M : Type*} (C4 C4inv T : M) : Prop :=
  T = C4 ∨ T = C4inv

/-- Record(s): `BOT-339`.
The three thirds of a tick occur in one fixed cyclic order on every tick.
Kind: chosen.
Without it: (open) -/
abbrev ThreeThirdsOrder (σ : Equiv.Perm (Fin 3)) : Prop :=
  σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0

/-- Record(s): `CRY-421`.
Choosing the `δ_9` Cartan parity twist and `s_9 = -1` spacetime parity signature in `E12`.
Kind: chosen.
Without it: (open) -/
abbrev Delta9CartanTwist (s9 : ℤ) : Prop :=
  s9 = -1

/-- Record(s): `CRY-739`.
Finite place count `B` and bit count `Q` at a limit sphere with `3 ≤ B`, `Q < B`, and `B < 2 * Q`.
Kind: chosen.
Without it: (open) -/
abbrev LimitSpherePlaceCount (B Q : ℕ) : Prop :=
  3 ≤ B ∧ Q < B ∧ B < 2 * Q

/-! ## 4. Readings, not hypotheses

These put-ins are readings, namings, observations, or archived top-down assumptions that do not
appear as hypotheses of Lean theorems in `Physics/` or `Reached/`, recorded here so the file is
the complete ledger:

- **`CRY-026`** (chosen): The machine is taken to be `E8` with its eight nodes in Bourbaki order,
  defining storeys `E0..E8`. Without it: (open)
- **`CRY-418`** (chosen): Extending the Dynkin diagram from `E8` to `E9..E13`, taking the node-`9`
  cut separating `E8` from `A3` in `E12`, and choosing the Wick factor `i` in `Spin(1,3)` boosts.
  Without it: (open)
- **`CRY-540`** (borrowed, observation): `n = 12` (`d = 3` spatial directions and one time) is
  read from `E12`, where `E8^⊥` has signature `(3, 1)`; `n = 12` is treated as an observation
  rather than derived. Without it: (open)
- **`CRY-027`** (chosen): Assigning Standard Model forces and carriers to nodes and slabs of `E8`
  (nodes 1, 3 colour; node 2 weak; node 4 hub / hypercharge; node 5 `B - L`; five slots,
  three alike and two). Without it: (open)
- **`CRY-028`** (borrowed): Identifying electric charge as `T_3 + Y` on the five slots with the
  conventional charge scale. Without it: (open)
- **`CRY-579`** (chosen): Length and speed units: one axis-step (half a cube side) has light speed
  `c = 1` (equivalently `c = 1 / 2` cube side per tick). Without it: (open)
- **`CRY-780`** (prescribed reading): Reading the walk's frequency `ν` along lattice proper time
  `T` as mass and the tick count `t` as the observer's time. Without it: (open)
- **`CRY-419`** (borrowed reading): Reading the complex `l^2` norm squared as quantum probability,
  discrete steps as time evolution, and `±E` conjugation as particle-antiparticle pairing.
  Without it: (open)
- **`CRY-420`** (borrowed reading): Reading `(l, f)` coordinates in `E10` as `1+1D` light-cone
  coordinates and `(E_+, E_-)` as energy-momentum. Without it: (open)
- **`CRY-422`** (borrowed reading): Reading Brillouin-zone corners, `L_{240}` Wilson gap, `C^4`
  Dirac spinors, and Cartan traces as 1-loop chiral anomaly cancellation. Without it: (open)
- **`CRY-437`, `CRY-438`** (chosen / borrowed): Structural choices (`ω_6`, `A_2^{(7,8)}`, `E_{13}`
  `Φ_8` projection, `C^2` Higgs doublet, Chevalley involution, Gell-Mann generators) and Standard
  Model readings (three generations, tree-level `sin^2 θ_W = 3/8`, EWSB, Peccei-Quinn, lattice QCD
  strong coupling). Without it: (open)
- **`CRY-455`, `CRY-456`** (chosen / borrowed): Structural choices and physics readings for `E10`
  DeWitt / BKL dynamics and `FCC12` discrete cosmology / FLRW templates. Without it: (open)
- **`CRY-462`, `CRY-463`** (chosen / borrowed): Structural choices and readings for `E8`
  wire-coordinate Gleason frames and affine `E9` `Z_5` / `Z_6 × Z_6` orbifold Yukawa witnesses.
  Without it: (open)
- **`CRY-465`, `CRY-468`, `CRY-469`** (chosen / borrowed): Structural choices and readings for
  `E1` horizon walks, `E10` real-root lifts, `E11`/`E12` Casimir / Hosotani / leptogenesis, and
  `FCC12` discrete Bianchi operators. Without it: (open)
- **`CRY-522`, `CRY-523`** (chosen / borrowed): `W8` projectors, `E8` norm-4 vectors, `T11`/`D10`
  matrices, web speed-squared, and discrete Vafa-Witten sum. Without it: (open)
- **`WAL-122`** (prescribed): Two-sided view at `E9` (the modem): waves from inside, bits from
  outside. Without it: (open)
- **`BOT-103`** (prescribed): A chronon `χ` is a unit quaternion with phase; a pair has eight
  numbers. Without it: (open)
- **`QUA-089`, `QUA-096`** (prescribed): A mark requires a meeting of two chronons; far places
  only turn a passing chronon and write nothing of the pair. Without it: (open)
- **`BOT-092`, `BOD-012`** (prescribed definitions): Light is a lone chronon meeting only at its
  endpoints; a body is two or more chronons that keep meeting. Without it: (open)
- **`BOT-088`–`BOT-095`, `EIN-097`, `EIN-098`, `QUA-074`–`QUA-076`, `WAL-114`–`WAL-117`**
  (archived top-down premises): Earlier top-down put-ins retained in `TopDown/` and `PREMISES.md`
  (net, lattice, flow weights, memoryless race, Bell grid cells, horizon first law, swelling
  world). Without it: (open)
-/

end Physics.PutIns
