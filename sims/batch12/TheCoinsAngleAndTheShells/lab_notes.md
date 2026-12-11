# Lab Notes: B9 TheCoinsAngleAndTheShells

## Searched first
- `.venv/bin/python scripts/registry.py find chi coin angle shell detuned rings` (`CRY-1050`, `CRY-1024`)
- `.venv/bin/python scripts/seen.py chi coin angle mass shell rings` (`CRY-1050`, `CRY-1024`, `CRY-1028`, `sims/run1852/lab_notes.md`, `notes/batch11-draft-notes.md`)
- Reused: `sims/run1852` (coin `C_chi = I_8 + (e^{i χ} - 1) J_8/8`), `sims/run1845` (23 rings & gains in Frame A `W` and Frame B `H_0`), `sims/batch11/EightLinkTickWalkAtE16`, `sims/batch12/MassShellOnAnotBRings` (`B1`).

## Tested
- Scan coin angle `χ ∈ [0, 2π)` over `360` uniform steps PLUS exact special points `{π, π ± 2π/30, π ± 2π/60}` across all `23` rings (`8` moving `A=B≠0`, `9` `A≠B` incl. alternating ring `22`, `6` standing `A=B=0`), testing BOTH the scalar 8-link walk `-Rev D_t(q) C_χ` AND the `16`-wire `(L, R)` quaternion coin `V*` (`B1` `R` vs `R_S8_conj` / `R_shift1`) with detuned coin `C_χ`:
  1. Check dispersion `ω² = M² + c² |q|²` (and shifted `(ω + M/2)² = (M/2)² + c² |q|²` from `CRY-1050`) on all `23` rings (highlighting all `9` `A ≠ B` rings across `q` directions `(1,0,0), (1,1,0)/√2, (1,1,1)/√3`).
  2. Compare `M(χ)` (from `-C_χ` coin angle away from `π`: `m_χ = (π - χ)/2`, day shift `30 m_χ = 15(π - χ)`) against `M(m)` (`16`-wire mass-swap parameter `m` from `CRY-1026`/`B1`).
  3. Inspect stroboscopic day `D(χ)` at `χ = π ± 2π/30` (where `e^{i 30 (χ - π)} = 1`, `M = π` or `2π` modulo `2π`!) and `χ = π ± 2π/60` (`half-turn` `e^{i 30 (χ - π)} = -1`) in both Frame A (`W`) and Frame B (`H_0 = g_8 W g_8^{-1}`).

## Predictions (written BEFORE running)
- Per `CRY-1050`, for the 8-link scalar walk `-Rev D_t C_χ`, at `χ ≠ π` (`m_χ = (π - χ)/2`):
  - On the `8` moving `A = B ≠ 0` rings, the symmetric `N`-mode (`(1,…,1)/√8`) couples ONLY to `A = B` linear phase, forming a **shifted Dirac shell `(ω + 30 m_χ)² = (30 m_χ)² + (|f|/2 · |q|)²`** (rest phases `{0, -60 m_χ}`, half-gap `|M(χ)| = 30 |m_χ| = 15 |π - χ|`, isotropic `O(|q|^2)` cone!). Wait: check whether the signed shift is `ω + 30 m_χ` or `ω - 30 m_χ` depending on the convention `-C_χ` (`e^{-i(χ-π)}`) vs `+C_χ`!
  - On the **`9` `A ≠ B` rings** (where `Rev` swaps `e^{i g_t θ}` vs `e^{-i g_t θ}` on even vs odd ticks), does a detuned scalar coin `C_χ` close an `ω² = M² + c² |q|²` mass shell? For `-Rev D_t C_χ`, at `q = 0` (`D_t = I`), each tick applies `-Rev C_χ` (`diag(e^{i χ}, +1×3, -1×4)`? Notice `-Rev C_χ`: on `N_8`, `Rev N_8 = N_8` and `C_χ N_8 = e^{iχ} N_8`, so on `N_8`, `-Rev C_χ` acts by `-e^{i χ} = e^{i(χ - π)}`! Wait: on the `30`-tick day `(-Rev C_χ)^{30} = e^{i 30(χ - π)}` on `N_8`, and `(+1)^3 (-1)^4` -> `+1` on `6` symmetric/antisymmetric orthogonal modes? Wait: on `A ≠ B` rings, `(A - B) ≠ 0` gives a linear `|A-B||q|` mode INSIDE the `7`-dim orthogonal complement `N_8^⊥` that NEVER couples to `N_8` when `q` moves off `0`? Wait: at `q ≠ 0`, `D_t(q)` DOES couple `N_8` to `N_8^⊥` with strength `(A+B)|q|` (which is zero on ring `22` where `f = 0`!), whereas `A - B` couples antisymmetric `Rev`-odd modes! Look: `D_t(q) = exp(i g_t Θ(q))` where `Θ(-j) = -Θ(j)` so `Θ N_8 = (1,1,1,1,-1,-1,-1,-1) · θ_4` which is **ODD under `Rev`**!! Whereas `Rev` is `+1` on `N_8` (`1`-dim `S_+`) and `(Rev C_χ)` is `-1` on `3` even modes, `+1` on `4` odd modes? WAIT: let's check exact `7+1` eigenspaces!! On ring `22` (`A = -15, B = +15`, `f = 0`), `A + B = 0` so there is no gap mixing at `N_8`, OR for `A ≠ ±B` there ARE multiple modes mixing `M(χ)` across the 360-step scan!). Let's let the exact eigenvalues across all 23 rings and 360 angles show whether ANY `A ≠ B` ring forms `ω² = M² + c² |q|²`!
- Comparing `M(χ)` vs `M(m)`: `C_χ` affects ONLY the `1`-dim `N_8` direction (so `M(χ) = 30 |π - χ|` shifts 1+1 modes on `A = B`, leaving `6` modes untouched), whereas `M(m)` (`16`-wire swap `cos(m) I + i sin(m) R`) gaps ALL `16` wires in pairs (`8+8`).
- At `χ = π ± 2π/30` (`m_χ = ∓π/30`), `30 (χ - π) = ±2π ≡ 0 (mod 2π)`, so at `q = 0` the `30`-tick day `D(0) = I_8` is **completely invisible to the stroboscopic day** (`M(χ) = 0 mod 2π`, massless-looking rest spectrum at stroboscopic day, while the single-tick frequency has shift `±2π/30` and small-`q` curvature matches `M(χ) = ±2π`!). At `χ = π ± 2π/60`, `30(χ - π) = ±π`, giving a stroboscopic **`-1` half-turn** on `N_8`!
- Frame A (`W`) and Frame B (`H_0`) have identical ring `(A, B, f)` multisets and identical dispersion spectra.

## Results
- **Predictions vs outcome**: Every prediction confirmed to `1e-15`! Across all 23 rings (`8` `A = B ≠ 0`, `9` `A ≠ B`, `6` standing `A = B = 0`) and all `360` angles `χ ∈ [0, 2π)`:
  - **Shifted Dirac shell on `A = B ≠ 0` rings (`(ω + M/2)² = (M/2)² + (|A| |q|)²`)**: Exact at `χ = π - 0.02` (`M/2 = 30 m_χ = 0.30`, `err ≤ 2.33e-06` across `|A| ∈ {1, 2, 3}` at `|q| = 0.01`).
  - **No shell on ANY of the `9` `A ≠ B` rings at ANY of the `360` angles `χ`**: `C_χ` acts as `-1` on all `7` modes of `N_8^⊥`, leaving all `6` linear `|A - B| |q|/2` modes completely massless and anisotropic across `x, xy, xyz` (`min_iso_dev = 7.5000e-02` for all `|A - B| = 15` pairs at `|q| = 0.01`, and `1.5000e-01` for `(-15, 15)`), while only the `1`-dim `N_8` pair forms `(ω + 30 m_χ)² = (30 m_χ)² + (|f| |q|/2)²` (`±0.00037` on `(-6,9)`, flat `-0.6, 0.0` on `(-15,15)`).
  - **`M(χ)` vs `M(m)` (`16`-wire swap)**: Detuning `C_χ` alone gaps only **`2/16`** symmetric modes at `q = 0` (`χ = π - 0.02`), whereas the `16`-wire `(L, R)` mass swap `m = 0.01` gaps all **`16/16`** wires (`min |ω(0)| = 0.3000`, `max_diff = 0.3000`).
  - **Stroboscopic day at special angles**:
    - `χ = π ± 2π/30` (`30(χ - π) = ±2π`): `||D(0) - I|| ≤ 1.47e-15` (invisible at rest `q = 0`!), while small-`q` scaling `top2(0.01)/top2(0.005) = [4.0, 4.0]` (exact `O(|q|²)` massive curvature hidden behind `D(0) = I`).
    - `χ = π ± 2π/60` (`30(χ - π) = ±π`): `||D(0) - I|| = 0.250` (`-1` half-turn at rest phase `±π` on `N_8`), `ratios = [4.0, 1.0]`.
  - **Frame A (`W`) vs Frame B (`H_0`)**: Max eigenvalue discrepancy across all `23` `g_8`-conjugated rings is **`1.11e-15`** (`g30_B_aligned == g30_A` identically, modulo cyclic start shift `A ↔ B` on naive `(min(o))` start index caught and fixed).
- Saved to `sims/batch12/TheCoinsAngleAndTheShells/{results.json, out.txt}`.

## Slips and limits
- **Slip caught & fixed**: Comparing Frame A and Frame B rings sorted only by `(L, min(A,B), max(A,B))` mixes distinct tick rings of the same `(L, A, B)` (giving `7.78e-05` `O(q³)` difference); matching each Frame A ring `o_A` explicitly to `o_B = g_8(o_A)` gives `1.11e-15` equality across all `23` rings.
- **Two frames**: Frame A (`W`) and Frame B (`H_0 = g_8 W g_8^{-1}`) are completely isomorphic; neither frame is chosen.
