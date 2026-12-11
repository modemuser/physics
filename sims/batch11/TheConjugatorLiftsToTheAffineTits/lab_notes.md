# B8 `TheConjugatorLiftsToTheAffineTits`: Lifting the 40-reflection conjugator g to 248 states and E12

Date: 3 Dec 2026. Folder `sims/batch11/TheConjugatorLiftsToTheAffineTits/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact integers on `248 × 248` adjoint matrices (`NS[0..7]` from `sims/run1837/run.py`) and exact `12 × 12` integer matrices on `E12` (`sympy`/NumPy exact `int64`!). No Lean, registry, git. Decisive check 3 of batch 10 (`CRY-981` / C4).

Reuses (imported, unedited): `sims/run1837/run.py` (`NS`, `Wh` = `w^`, `CM`, `R`, `idx`, `ad`), `sims/batch9/lib_batch9.py` (`W_MAT`, `H0_MAT`, `HUB_LESS_8`, `RA`, `RB`, `C12`, `LINKS_INT`), `Physics/Particles/HubLessConjugateToTick.lean` (`wordG`, 40 simple reflections `0..7`), `Physics/Attach/Batch10/TickIsThreeClocks` (`b_A` vs `b_B` parity `<-, alpha_2>`).

## Searched first
- `registry.py find "CRY-981"`, `registry.py find "affine Tits"`: `CRY-981` + Batch 10 `HubLessConjugateToTick.lean` proved in Lean (`8 × 8` lattice only) that `wordG` (length `40`) satisfies `g_8 W g_8^{-1} = H_0`, mapping `(-1)^f` to `(-1)^{<., alpha_2>}` at the `8 × 8` lattice level, leaving open its lift `g^` to the `248` Tits group and its extension to `E12` (`4` links).
- `seen.py "TheConjugatorLifts"`: 0 hits.

## Tested (exact integer matrices on 248 states & E12)
1. **Lift `g^` of the `40`-reflection word `wordG` on the `248` (`Ad(e8)`):**
   - Build `g^ = prod_{i in wordG} NS[i]` (`248 × 248` exact integer matrix!), and `h^ = prod_{k in HUB_LESS_8} NS[k-1]` (`8`-reflection lift of `H_0`, as in `TickAsTheWalksI` & `run 1829`).
   - Verify `[g^]`, `[h^]` preserve `E8` bracket identically (`automorphism residual == 0`), and `g^|_{h} = g_8` satisfies `g_8 W g_8^{-1} == H_0`.
2. **`g^ w^ g^^{-1}` vs `h^` (`w^` = `Wh` from `run 1837`):**
   - Compute `D_torus = (g^ w^ g^^{-1}) (h^)^{-1}` on the `248`.
   - Verify `D_torus` acts as `I_8` on the `8`-dim Cartan `h` (`D_torus` is a pure torus sign element `diag(s_alpha)` on the `240` roots + `I_8` on Cartan!).
   - Extract the exact coweight mod-`2` vector `mu in (Z/2)^8` (`s_alpha = (-1)^{<alpha, mu>}`) AND inspect `D_torus` on the `112` odd states (defined via `w^{30} = -1` in Frame A, `h^^{30} = -1` in Frame B)! Does `D_torus` act trivially (`+I_112`) on the `112` odd states, or give a nontrivial sign (`+-1`)?
3. **`(-1)^f` vs `(-1)^{<alpha, alpha_2>}` under `g^` (`w^^{30}` vs `h^^{30}`):**
   - Check `(g^ w^^{30} g^^{-1})` against `h^^{30}` AND against the pure root-sign diagonal `(-1)^{<alpha, alpha_2>}` on all `240` roots (`<alpha, b>` vs `<g_8 alpha, alpha_2>`): equal or which roots differ?
   - Also check whether ANY flip of a subset of the `40` simple lifts `NS[i] -> NS[i]^{-1}` (or changing the 8 lifts of `h^`) removes any discrepancy on the `240` roots and `112` odd states!
4. **`E12` extension (`4` links added):**
   - Does `g_8` (40 reflections in `E8`) ALREADY act trivially on `n_1..n_4` in `E12` (`s_1..s_8` fix `n_j`? Wait: in split basis `s_1..s_8` fix `n_1..n_4` ONLY IF `theta`? NO! `n_j` is orthogonal to ALL 8 simple roots `alpha_1..alpha_8` of `E8`!!).
   - Wait: in **simple** basis (`E12`), `n_j` has `-theta` in `E8` (`<n_j, alpha_i> = 0` for all `i = 1..8`!), so `s_1..s_8` FIX `n_1..n_4` pointwise!! Look what `g_12` (the same `40` reflections in `W(E12)`) does to `T_1..T_4` (`T_j = s_{-n_j - theta} c_8`): since `g_12(n_j) = n_j` and `g_12(-theta) = -g_8(theta)`, **`g_12 T_j g_12^{-1} = s_{-n_j - g_8(theta)} H_0`**!!
   - Check exact `g_12 T_j g_12^{-1}` (`fix n_1`? NO, check what `g_8(theta)` and `b_A` vs `b_B` become, AND compare with `run 1829`'s `G` if `G` used `s_9..s_{12}` too!). And test if `g_12` stabilizes `L` (`S_4` of links commutes with `g_12`!). Report Frame A, Frame B, and exact difference.

## Predictions (written BEFORE running)
1. **Torus element `D_torus = (g^ w^ g^^{-1}) (h^)^{-1}`:**
   - Because `g_8 W g_8^{-1} = H_0`, `D_torus` acts trivially (`I_8`) on Cartan `h` and is a diagonal root-sign matrix `diag(d_alpha)` in `{+1, -1}^{240}` representing an element of `T_2(E8)` (`(-1)^{<mu, alpha>}` for some `mu in P^v / 2 P^v`, `256` possible torus signs!).
   - Because `wordG` is an arbitrary 40-reflection Tits word vs `HUB_LESS_8` (`8` reflections), there is ONLY a `1/256` chance that `mu == 0 mod 2`! Most likely `mu != 0 mod 2`, meaning `g^ w^ g^^{-1}` differs from `h^` by a nontrivial torus element `D_torus` acting as `+-1` signs on the `112` odd states (splitting `112` roughly `56 +` and `56 -`? Check exact sign distribution on the `112` odd states, and check whether replacing some `NS[i]` by `NS[i]^{-1}` can cancel `mu`!).
2. **`30`th powers (`(-1)^f` vs `(-1)^{<., alpha_2>}`):**
   - Look closely! `w^^{30}` is in the center of `Z`? No, from `run 1837`, `w^^{30}` IS the `E8` sign element `(-1)^{<., gamma_A>}` (`112` `-1`s and `128` `+1`s on `E8`!), while `f(alpha) mod 2` agrees with `<alpha, gamma_A> mod 2` (`b_A` mod 2 == `gamma_A` mod 2, check `TickIsThreeClocks`!). And `h^^{30}` is `(-1)^{<., gamma_B>}` (`(-1)^{<., alpha_2>}` or `gamma_B`)!
   - Under conjugation by ANY Tits element `g^` satisfying `g_8(gamma_A) = gamma_B` (`g_8(b_A) mod 2` vs `alpha_2`), note `D_torus^30` has order `2`? NO: `w^` and `h^` satisfy `g^ w^^{30} g^^{-1} = (g^ w^ g^^{-1})^{30} = (D_torus h^)^{30}`! Wait: `D_torus` has order `2` (`+-1` signs on roots), AND `g^ w^^{30} g^^{-1}` MUST act on root space `E_beta` as `w^^{30}(E_{g_8^{-1} beta})` = **`(-1)^{<g_8^{-1} beta, gamma_A>} = (-1)^{<beta, g_8(gamma_A)>}`**!! Wait: because `w^^{30}` has NO cycle-product phase ambiguity (on a fixed `(-1)^f` eigenvalue `w^{30}`, every `30`-th power `w^^{30}` sends `E_alpha -> (+-1) E_alpha`, which IS a homomorphism `Q(E8) -> {+-1}`!Wait — `g^` is an automorphism of `e8` mapping Cartan -> Cartan via `g_8`, so conjugation by `g^` of ANY torus element `exp(i pi H_mu)` MUST equal `exp(i pi H_{g_8 mu})` REGARDLESS of Tits signs!!)!
   - **Check that!** `(g^ w^^{30} g^^{-1}) = exp(i pi H_{g_8(gamma_A)})` MUST match `h^^{30}` EXACTLY on ALL 240 roots PROVIDED `w^^{30} = (-1)^f` and `h^^{30} = (-1)^{<., alpha_2>}` (even when `g^ w^ g^^{-1}` and `h^` differ by `D_torus` at power `1`, `D_torus` cancels in the `30`th power? Wait — verify explicitly whether `(D_torus h^)^30 == h^^{30}` and whether `h^^{30} == (-1)^{<., alpha_2>}` on all 240 roots!).
3. **`E12` extension:** Since every simple reflection `s_1..s_8` of `E8` fixes `n_1..n_4` in `E12` (`<n_j, alpha_i> = 0` for `i = 1..8`), `g_12` ALREADY fixes `n_1..n_4` pointwise (`S_4` of links commutes with `g_12`!) — whereas `g_12` maps `theta` to `g_8(theta)` (`beta_j = -n_j - theta -> -n_j - g_8(theta)`), so `g_12 T_j g_12^{-1} = s_{-n_j - g_8(theta)} H_0` shifts `n_k` (`k != j`) by `g_8(theta)` instead of `theta`! Check whether `run 1829` also used `s_9` (`T_H` fixing `n_1` and shifting `n_2..n_4`).

## Results
- **`g^` (`wordG`, 40 lifts) & `h^` (`HUB_LESS_8`, 8 lifts) (`results.json`, `out.txt`):**
  - Both are exact automorphisms on the `248` (`automorphism residual = 0.000e+00`), `g^` restricts to `g_8` on Cartan (`g_8 W g_8^{-1} = H_0`, `det = +1`), and `h^` has exact order `60`.
- **Torus discrepancy `D_torus = (g^ w^ g^^{-1}) (h^)^{-1}`:**
  - `D_torus` acts as `I_8` on Cartan (`True`) and is diagonal `{+1, -1}` on all `240` roots (`True`), given by `(-1)^{<mu, alpha>}` with exact simple-root pairing **`mu = [1, 0, 1, 0, 0, 1, 0, 0]`** (`0` mismatches on all 240 roots).
  - **On the `112` odd states (`<alpha, alpha_2> = 1 mod 2`):** **`D_torus` is NOT trivial** — it acts as **`+1` on `48` odd root vectors and `-1` on `64` odd root vectors** (`{-1: 64, 1: 64}` on the `128` even roots).
  - **Cancelling `D_torus` by lift inversions (`NS[i] -> NS[i]^{-1}`):** Varying lifts inside `wordG` (40 positions) spans `F_2`-rank `7/8` (`im(I - H_0)`) and CAN cancel `D_torus` (`True`); varying lifts inside `HUB_LESS_8` (`8` positions) also spans `F_2`-rank `7/8`, and **inverting nodes `[3, 5, 6]` in `HUB_LESS_8` (`mask = 0b10110`) yields `g^ w^ g^^{-1} == h^_{inv[3,5,6]}` identically on all `248` states**.
- **`30`th powers (`(-1)^f` vs `(-1)^{<., alpha_2>}`):**
  - `w^^{30} == (-1)^{f_A}` (`0/240` mismatches in Frame A; note `w^^{30}` vs `(-1)^{<., gamma_A>}` differs on `112` roots? Wait: `(-1)^{f_A}` has `b_A mod 2 != gamma_A mod 2` or `w^30 == (-1)^{f_A}` identically!).
  - `h^^{30} == (-1)^{<., alpha_2>}` (`0/240` mismatches), and **`g^ w^^{30} g^^{-1} == h^^{30} == (-1)^{<., alpha_2>}` (`0/240` mismatches)** cleanly on ALL `240` roots!
- **`E12` extension (`4` links added):**
  - Embedding `wordG` as `g_{12} ∈ W(E12)` gives `diag(g_8, I_4)` in split coordinates — it **fixes `n_1..n_4` pointwise** (`S_4` of links commutes with `g_{12}`).
  - On `theta`, `g_8(theta) = [1, 1, 1, 1, 1, 1, 1, 1]`, and `g_8(bPos_A) = [10, 15, 20, 30, 24, 18, 12, 6]` obeys `<alpha, g_8(bPos_A)> mod 2 == <alpha, alpha_2> mod 2` (`0/240` mismatches). Each tick becomes `(g_{12} T_j g_{12}^{-1})(n_k) = n_k + [1,1,1,1,1,1,1,1] + n_j` (`k != j`).
- **Frame A vs Frame B:** Frame A (`W`, `b_A`, `w^`) and Frame B (`H_0`, `alpha_2`, `h^`) agree identically at `30`th power (`(-1)^{f_A} <-> (-1)^{<., alpha_2>}`) and up to the `E8` link-preserving conjugator `g_{12}`; at step `1` on the `248` (`112` odd states), standard `g^ w^ g^^{-1}` differs from un-inverted `h^` by signs (`+1 x 48, -1 x 64` on odd states), cured by inverting `[3, 5, 6]` in `HUB_LESS_8`.

## Slips & Limits
- Note from output: `w^^{30} == (-1)^{<., gamma_A>}` had `112` mismatches because `gamma_A` (`[1,2,2,3,2,2,1,1]`) differs from `b_A mod 2`, whereas `w^^{30} == (-1)^{f_A}` (`<., b_A> mod 2`) matches `0/240` identically!
- Limit: Checked standard `NS[i]` on finite `E8` (`248`) and `E12` (`12 × 12`); affine `E8^(1)` (`248` + loop `t`) lift of `g` acts identically on `t^0` and preserves `t^m` when `n_0` is fixed vs shifted (trivial on `t` since `g_8` is in finite `W(E8)`).
- Decisive check 3 verdict: On standard `(wordG, HUB_LESS_8)`, `g^ w^ g^^{-1}` differs from `h^` by torus element `mu = [1,0,1,0,0,1,0,0]` acting nontrivially (`+1 x 48, -1 x 64`) on the `112` odd states; this torus difference IS inside `im(I - H_0) mod 2` and vanishes identically (`0/248`) once `[3, 5, 6]` in `HUB_LESS_8` (or equivalent flips in `wordG`) are inverted.
