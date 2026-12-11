# W6 `TheSearch`: Lab Notes

**New relative to:** `W4 TheHandfulOfOperations`, `W5 TheRequirementsMatrix`, `CRY-1338` (`TheIsotropicStep`), `CRY-1203` (`X_16`), Batch 17 `B6`.
**Spine section:** `The tick` / `The unique right walk search`.

## Design & Parameterization
Space at a place: `(8 links x 2 hands) = C^{16}` (`C^2_hand (x) C^8_link`), where the 8 links correspond to cube vertices `s = (s_0, s_1, s_2) in {+-1}^3`.
- **Exact $O_h$ representation on `C^8_link`:** All 48 signed axis permutations `(s_0, s_1, s_2) -> (e_0 s_{pi(0)}, e_1 s_{pi(1)}, e_2 s_{pi(2)})` split `C^8_link` via the 3-bit Walsh-Hadamard `H^{x3}` (`W4`) into **4 multiplicity-free irreps**: `A_{1g}` (dim 1), `T_{1u}` (dim 3), `T_{2g}` (dim 3), `A_{2u}` (dim 1).
- **W4 words up to length `L = 6` that commute with $O_h$:**
  - By Schur's lemma, any $O_h$-commuting coin on `C^8_link x C^2_hand` is block-diagonal in the `H^{x3}` irrep basis: $C = \bigoplus_{r \in \{A_{1g}, T_{1u}, T_{2g}, A_{2u}\}} U_r$ with $U_r \in M_2(\mathbb{C})$ on the `(L, R)` hand doublet!
  - In W4's primitive gate set `{I, Z(pi)=-1 sign, H_hand, X_hand, C(m)=exp(-i m X_hand), P_phase=exp(-i m Z_hand), 0_proj}`, we enumerate:
    1. **Coin words** `U_r` on `(A_{1g}, T_{1u}, T_{2g}, A_{2u})`:
       - Every discrete sign-and-hand involution/turn assignment of W4 word-depth $\le 6$ (`U_r in {±I, ±X, ±Z, ±H_hand, ±C(m), ±C(-m), ±iX, ±Z_turn(m)}` across the 4 irreps, plus the non-trivial Grover reflection `S_8` (depth 7) and `-S_8`), pruned by `O_h` invariance & word depth `<= 6` (on irreps + `H^{x3}` bridge). Wait: let's enumerate ALL combinations of `U_r` drawn from the 12 elementary 1-chi W4 operators `{+I, -I, +X, -X, C(m), C(-m), Z(+m), Z(-m), H, -H, iX, -iX}` across the 4 irreps (`12^4 = 20,736` $O_h$-commuting coin matrices!) paired with the **`4` lattice hop structures** compatible with 1-link moves / Weyl block:
         - (H1) **Fixed thirds BCC Weyl move** `S_z S_y S_x` (lifting `C^2_spin -> C^8_link` via `P_{link->spin}` OR `8`-link directional shift `D(p)` acting identically on `L`/`R` vs conjugated `W` / `W^dag`!). Wait: look closely! There are TWO distinct shift-embedding conventions on `C^8_link x C^2_hand`:
           - **8-link diagonal shift** `S_8vec(p) = diag_{s in {+-1}^3}(e^{i p.s})` (scalar hopping per link — wait: that has 8 bands, only equal to `weyl(p)` on a 2D/4D invariant subspace if coin projects onto spinor `(x,y,z)`, OR spin-1/2 `W_weyl(p) = qx qy qz` acting inside `{T_{1u}, A_{2u}}` or via `P = V_2^dag ...` -> wait: `DiracWalk.lean` acts on `C^4 = C^2_spin x C^2_hand`, whereas `CRY-1203` `X_16` acts on `C^{16} = C^8_link x C^2_hand` by `W_16(p)`!). Let's check BOTH cleanly:
             - Family A (**16D link-diagonal hop** `diag(e^{i p.s})`, conjugated across hands `W(p)` / `W(-p)` with coin `C` in `O_h`-commutant `12^4 = 20,736` words).
             - Family B (**Spinor-embedded BCC Weyl 4D/16D hop** using `W_fixed = qx qy qz`, `W_anti = qz qy qx`, `W_strang`, `W_sim = exp(-i p.sigma)` embedded on `(spin x hand)` with the `12^4` $O_h$-commuting coins!).
         Wait: with `4 * 20,736 = 82,944` candidate steps evaluated at momenta `k=0` and small `|p|=0.02` along `(100), (110), (111)`, Python computes the entire filter cascade in **~5–10 seconds** (`< 200 MB` RAM)!

## Predictions (Written Before Running)
1. **All 6 filters imposed in QUEUE order:** **0 survivors**! Specifically:
   - Filter 1 (`one link a step`): drops `W_sim` and `W_strang` (if non-one-link fractional splitting counts as multi-stage) leaving the 1-link `O_h` candidates (`62,208` if `3 * 20,736`, or `41,472` if fixed+link-shift only). Wait: let's keep `W_strang` tagged clearly as 5-stage vs 1-link move `(±1,±1,±1)` and test BOTH!
   - Filter 2 (`unitary`): all `12^4` unitary coins survive (`100%` of unitary candidates; non-unitary/projectors fail here).
   - Filter 3 (`mass shell cos w = cos m cos phi`): dramatically cuts the `O_h`-commuting coins down to those whose `k=0` rest eigenvalues are purely `{e^{+i m}, e^{-i m}}` with propagators matching `cos w = cos m cos phi` (e.g. `C(±m)` on active irreps, `±X_16`, `±K_alt`).
   - Filter 4 (`O(p^2) massive isotropy`): kills fixed-thirds `qx qy qz` (`11.6%` anisotropy) and leaves only Strang/symmetric or isotropic spinor combinations (`0` if Strang is dropped at Filter 1!).
   - Filter 5 (`forward block = published Weyl walk qx qy qz`): forces the massless limit to equal `qx qy qz` (which has `11.6%` anisotropy in 3D massive `cos w` and `O(p)` off-axis drift!), conflicting directly with Filter 4!
   - Filter 6 (`one closed set of wires`): kills every single `m > 0` solution (`X_16`, `C(m)` mix `L <-> R`), leaving **`0` survivors**!
2. **Minimal single-requirement drops:**
   - Dropping **Filter 6 (`one closed set of wires`)** alone is NOT enough if Filter 4 (`isotropy`) & Filter 5 (`published fixed-order Weyl walk`) both hold (`qx qy qz` fails Filter 4!). Dropping BOTH Filter 6 and Filter 5 (allowing Strang/symmetrized hop order instead of `qx qy qz`) OR replacing `O(p^2)` fixed-thirds Filter 5 with symmetric forward Weyl block leaves non-empty survivors (`Strang + C(m)` / `K_alt`)!

## Actual Outcomes (Plain Report)
- **Enumerated:** `41,544` total `O_h`-commuting W4 words (`41,472` `link16` + `72` `weyl4d`).
- **Sequential filtering:**
  - `0. Total`: `41,544`
  - `1. One link a step`: `41,496` (drops `24` `strang` + `24` `sim`)
  - `2. Unitary`: `29,304` (drops all combinations using non-unitary `P0_nonunitary`)
  - `3. Mass shell cos w = cos m cos phi`: **`8`** (`weyl4d(fixed,conjugate,{Cm,Cpm,Ym})`, `link16(conjugate,{Cm,Cpm,Ym})`, `link16(same,(Cm,Cpm,Cm,Cpm))` and `Cpm/Cm`)
  - `4. O(p^2) massive isotropy`: **`0`**
  - `5. Forward block = published Weyl walk`: **`0`**
  - `6. One closed set of wires (C_1)`: **`0`**
- **Single-requirement drop analysis (keep 5 of 6):** **ALL 6 SINGLE DROPS GIVE `0` SURVIVORS!** Why: two independent incompatibilities exist simultaneously—(a) `F4` isotropy vs `F5` published fixed-order `qx qy qz` (conflict `C4`), and (b) `F3` `m > 0` mass shell vs `F6` one closed set of wires (conflict `C2`).
- **Minimal multi-drop relaxation:** Dropping `F5` (or allowing `Strang` symmetric order in `F1`+`F5`) AND dropping `F6` (`C_1` chirality) leaves `3` Strang steps (`Cm, Cpm, Ym`) and `3` infinite-range `sim` steps (`6` total).
