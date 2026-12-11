# N2: The Phase of a Root (Machine side, E8 only)

- **Searched first:** `registry.py find "complex structure"`, `"clock of four"`; `seen.py "complex structure"`, `"clock of four"`; `sims/batch24/F6_QuaternionTurnsOfE8/`.
- **Tested:**
  1. Lattice-preserving complex structures `I² = -I₈` (`Iᵀ C I = C`, `I(rl) = rl`): size of the conjugacy class of `F6`'s `I` in `W(E8)` (computing exact centralizer / orbit size, plus sampling other `I² = -I₈` elements in `W(E8)`).
  2. Spectrum of `W` (`9` reflections, `W¹⁵ = s_γ`) vs `c₈` (`8`-reflection E8 Coxeter element `[4,2,3,5,1,6,7,8]`, `c₈¹⁵ = -1`):
     - `W` has eigenvalues `{1 (×1, dayVec), -1 (×1, γ), e^{±2πi m/30} for m=6,10,12}` -> check that ZERO real complex structures `J² = -1` commute with `W` because `+1` and `-1` have odd multiplicity `1`.
     - `c₈` has four `2`-planes `m ∈ {1, 7, 11, 13}`, yielding `2⁴ = 16` orthogonal complex structures `J_c(ε₁, ε₇, ε₁₁, ε₁₃)` (`ε_m ∈ {±1}`).
  3. Whether any of the `16` structures `J_c` preserve the E8 lattice or map any roots to roots, plus properties of nearest rounded integer maps `round(J_c)`.
- **Predictions (before running):**
  1. Many lattice complex structures `I` exist in `W(E8)` (`F6`'s `I` has `15,120` conjugates with `|Cent| = 46,080` -> let's verify!), and `W` commutes with none of them.
  2. `W` itself commutes with `0` real `J` (`+1, -1` odd multiplicity); `c₈` has `16` commuting orthogonal complex structures (`m ∈ {1, 7, 11, 13}`), and **0 of the 16** have integer entries or map all `240` roots to roots.
  3. Nearest integer matrices `round(J_c)` fail to preserve `C_E8` and/or `J² = -I₈`.
- **Results:**
  - P1 confirmed (`out.txt`): `F6`'s `I` has `|Cent_{W(E8)}(I)| = 46,080` and conjugacy class size `15,120` in `W(E8)` (`J, K` lie in the same class); `0` of those `15,120` commute with `W` (`w_comm = 0`). Also `W^10` does NOT satisfy the Eisenstein polynomial `x² + x + 1 = 0` (`False`, since `W^{10}` fixes `dayVec` and `γ` with `+1`).
  - P2 confirmed: `W` (`9` reflections) has `+1` (`×1`, `dayVec`) and `-1` (`×1`, `γ`), so `0` real complex structures commute with `W`. The 8-reflection E8 Coxeter element `c₈` (`c₈¹⁵ = -1`) has `4` eigenplanes `m ∈ {1, 7, 11, 13}` and `2⁴ = 16` commuting complex structures `J_c`, of which `0` preserve the lattice (`max_integrality_err ∈ [0.464, 0.495]`) and `0` map any root to a root (`0/240` for all `16`).
  - P3 confirmed: rounded integer maps `round(J_c)` fail both `Mᵀ C M = C` and `M² = -I₈` for all `16` sign choices (mapping only `4..46` of `240` roots back to `rl`).
- **Slips & limits:** Note distinction between `W` (9 reflections, `W_commuting_real_complex_structures = 0`) and `c₈` (8 reflections, `16` eigenplane structures, none lattice-preserving). Only the `I` conjugacy class of `F6` was enumerated (`15,120` elements); other `I² = -1` classes in `W(E8)` (if any; random sampling found only trace `0` in the same class) would still fail to commute with `W`.
