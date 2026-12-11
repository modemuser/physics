# Run 2255: Image of all 240 E8 roots under `round` and on the 5-fold screen (Step 3)

## Search before writing
- `python3 scripts/seen.py gluons leptons quarks Pi5`
- `python3 scripts/registry.py find three generations phi screen`

What earlier records already hold:
- `CRY-1509` & `CRY-1561`: in the tick's frame (`labels.tick_frame_label`), the 240 roots sort into 7 count classes (`2, 6, 60, 52, 60, 50, 10`) that are functions of the day sum `f = <alpha, b>` (except at `f = 0` where three classes meet: gluons, `W`, and neutral singlets); steady part encodes `-6 Y`, period-2 (`u_2`) encodes `T_3`, period-3 (`V_3`) encodes colour, and period-5 (`V_5`) encodes the generation ripple (`0` ripple on colourless `W`, `e^c`, `nu^c`, etc.? wait: colourless `L`, `e^c`, `nu^c` have zero `V_3` ripple).
- `CRY-1614` & `CRY-1623`: under the four-frame map `frame` (`f(C_4^i alpha)`), 32 of the 128 matter roots are space-like (`|T| = 2`, interval `+2`, all coloured quarks in old labels) and 96 time-like; in `labels.old_label`, the empty link steps with the generation.
- `CRY-1676` & `CRY-NEW-1`: the five chi roots (`five_chi`) sum to `-b` and form 5 of the 8 edges of the tick's nine-cell; under `Pi_5` all five collapse to one point.
- `CRY-NEW-5` & `CRY-NEW-12`: `round = Pi_5 o Lambda` (`Lambda = W^2 + W^-2 - I`) maps E8 lattice points into link lattice `M` with isotropic Frame (T) covariance `{4, 4, 4}`.
- What is NEW here: placing all 240 roots simultaneously under `round` (Minkowski norm, causal kind, own time `T`, spatial direction `space_tau`), on the 72-degree screen `V_(5,1)`, and in the complementary window `(V_(5,2), V_4)`, cross-tabulated by BOTH `labels.old_label` and `labels.tick_frame_label` (`kind`, `charge`, `generation`).

## Goal
Using `physics.screen` and `physics.labels` (both `old_label` and `tick_frame_label`), compute for every one of the 240 E8 roots:
1. Image `m = round_map(r)` in link coordinates `M`: Minkowski norm `m^T (I_4 - J_4) m` (null, time-like, space-like, zero), own time `T = sum(m)`, spatial vector `space_tau(m)` (magnitude and unit direction).
2. Projection `(x, y)` onto the 72-degree screen `V_(5,1)` (radius `r_screen`, angle, golden ladder spacing if any) and complementary projections `(u, v)` onto `V_(5,2)` (`r_52`) and `w` onto `V_4` (`|w|_4`).
3. Full cross-tabulation by `kind`, `charge`, and `generation` in both `tick_frame_label` and `old_label`, plus the exact location of the five chi roots (`five_chi`) and `round_coset(r)`.

## Predictions (written BEFORE running `run.py`)
- **P1 (Gauge roots under `round`):** Neither tick-frame `gluon`s nor tick-frame `W` bosons will land null under `round`. Because `W` = `+-u_2` and `Lambda(u_2) = u_2`, `round(+-u_2) = +-(1, 1, 1, -2)`, which has `T = +-1` and space-like Minkowski norm `+6`. Tick-frame `gluon`s lie in `V_3 + V_5`, so `round` scales their `V_3` projection by `-2` and kills `V_5`, giving `T = 0` and purely space-like norm (`+8`, since `|-2 * A2_root|^2 = 8`). In `old_label`, gauge roots cut across tick eigenspaces and will scatter across multiple norms/times.
- **P2 (Leptons vs quarks separation in time or space):** In `tick_frame_label`, ALL colourless roots (`W`, `L`, `e^c`, `nu^c/singlet`, and colourless conjugates) have zero `V_3` component (`P_3 r = 0`), so their `round` images lie in `span((1,1,1,0), (1,1,1,-2))`, whose `space_tau` vectors are strictly collinear along the single spatial axis `+- (1, 1, -1) / sqrt(3)` (zero transverse component perpendicular to `(1, 1, -1)`). Colour-charged quarks (`Q`, `u^c`, `d^c`, `X`, `gluon`) have non-zero `V_3` projection and therefore acquire non-zero transverse spatial components in the plane orthogonal to `(1, 1, -1)`. Time `T` tracks charge / hypercharge (`b`, `u_2`) rather than cleanly separating quarks from leptons. In `old_label`, quarks and leptons will not stay cleanly separated along that axis.
- **P3 (Three generations on the screen `V_(5,1)` vs golden ladder `phi^n`):** Under `W`, `V_(5,1)` rotates by 72 degrees and `V_(5,2)` by 144 degrees, preserving screen radius `r_screen` along every `W`-orbit. Therefore the 240 roots will occupy a small discrete set of concentric rings on `V_(5,1)` (with `sqrt(5) <-> -sqrt(5)` dual radii on `V_(5,2)`), and the 20 pure-`V_5` movers (`r_V4 = 0`) will split into two concentric 10-gons whose radius ratio is exact `phi` (`r_51 / r_52 = phi` and `1/phi`). In `tick_frame_label`, generations (`'1'`, `'2'`, `'r'`) should map cleanly to distinct `r_screen` / `r_52` radius pairs (golden ladder rungs), whereas in `old_label` generations `1..4` come from `E_6..E_8` storeys and will mix across screen radii.
- **P4 (Where the five `chi` go):** Since `W chi_k = chi_{(k+1)%5}` (`<chi_k, b> = -6`), all five chi have `P_2 = P_3 = 0` and project onto `-b/5` in `V_4` (`|P_V4 chi|^2 = 6/5`). Hence under `round`, all five collapse to the single **time-like** point `m = (-1, -1, -1, 0)` (norm `-6`, `T = -3`, `space_tau = (-1/2, -1/2, 1/2)` along the lepton/colourless axis); on `V_(5,1)` and `V_(5,2)` they form a regular pentagon (`|P_5 chi|^2 = 4/5`); and in `tick_frame_label` all five carry `e^c` (`charge = +1`).

## Results (from `out.txt`, `results.json`)

1. **Overall `round = Pi_5 o Lambda` census over all 240 roots:**
   - Causal kind: `82` `null`, `128` `space-like`, `10` `time-like`, `20` `zero` (total 240).
   - Minkowski norms `|m|^2`: `{-6: 10, 0: 102, 2: 60, 4: 60, 6: 2, 8: 6}`.
   - Own time `T = sum(m)`: `{-3: 8, -2: 28, -1: 56, 0: 56, 1: 56, 2: 28, 3: 8}`.
   - Cosets in `E8 / Lambda E8 = Z/2 x Z/2`: `{'(0, 0)': 72, '(0, 1)': 56, '(1, 0)': 56, '(1, 1)': 56}`.

2. **Gauge part (`W` and gluons) vs null roots:**
   - In `tick_frame_label`, ALL 8 gauge roots (`6` `gluon`, `2` `W`) are **space-like** (`0` null): `gluon` has norm `+8`, `T = 0`, `s_perp = sqrt(8) = 2.828427`, `r51 = 0`; `W` (`+-u_2`) has norm `+6`, `T = +-1`, `s_perp = 0`, `r51 = 0`.
   - The `82` strictly **null** roots under `round` in `tick_frame_label` are `L` (`20`), `Lbar` (`20`), `u^c` (`15`), `ubar(u)` (`15`), and `X` (`12`) (`T != 0`: `L`/`Lbar` have `|T| in {1, 2}`, `u^c`/`ubar` have `|T| = 2`, `X` has `|T| in {2, 3}`).
   - In `old_label`, gauge roots mix: `2/6` `gluon` and `2/2` `W_boson` are null, `4` are space-like (`s_perp > 0` for 6, `0` for 2).

3. **Leptons vs quarks in time and space:**
   - **Time `T` does NOT separate leptons from quarks** (tick-frame leptons span `T in {-3..+3}`, quarks span `T in {-2..+2}`; `T` tracks charge/hypercharge combinations).
   - **Spatial transverse radius `s_perp` (distance from the axis `n = (1, 1, -1) / sqrt(3)` in `space_tau`) separates them 100% cleanly in `tick_frame_label`:**
     - `70 / 70` colourless leptonic roots (`L`: 20, `Lbar`: 20, `e^c`: 5, `ebar`: 5, `nu^c/singlet`: 20) plus the `2` `W` bosons have **`s_perp = 0`** (purely collinear with `n`, or zero vector for `nu^c/singlet`).
     - `150 / 150` quarks (`Q`: 30, `Qbar`: 30, `u^c`: 15, `ubar(u)`: 15, `d^c`: 30, `dbar`: 30) plus `12 / 12` `X` have **`s_perp = sqrt(8/3) = 1.632993`**, and the `6` `gluon`s have **`s_perp = sqrt(8) = 2.828427`**.
     - Causal kinds also distinguish matter species in `tick_frame_label`: `e^c`/`ebar` (`10`) are the ONLY **time-like** roots (norm `-6`); `nu^c/singlet` (`20`) are the ONLY **zero** roots; `L`/`Lbar` (`40`), `u^c`/`ubar` (`30`), and `X` (`12`) are **null**; `Q`/`Qbar` (`60`, norm `+4`), `d^c`/`dbar` (`60`, norm `+2`), `W` (`2`, norm `+6`), and `gluon` (`6`, norm `+8`) are **space-like**.
   - In `old_label`, quarks and leptons do **not** separate: leptons split `s_perp == 0` (`12`) vs `s_perp > 0` (`20`), and quarks split `s_perp == 0` (`28`) vs `s_perp > 0` (`68`).

4. **Screen (`V_(5,1)`), window (`V_(5,2), V_4`), and generations:**
   - Across all 240 roots, the radii `(r51, r52, rv4)` take only **6 exact triples**:
     - `n = 20`: `r51 = 0`, `r52 = 0`, `rv4 = sqrt(2) = 1.414214` (`|V_5|^2 = 0`, `None`: `gluon`, `W`, `X`).
     - `n = 100`: `r51 = r52 = sqrt(2/5) = 0.632456`, `rv4 = sqrt(6/5) = 1.095445` (`|V_5|^2 = 4/5`, ratio `r51/r52 = 1 = phi^0`): **all `100` `tag_1` roots** (`Q, Qbar, u^c, ubar, e^c, ebar`).
     - `n = 50 + 50 = 100`: `(r51, r52) = (sqrt((3-sqrt(5))/5), sqrt((3+sqrt(5))/5)) = (0.390879, 1.023335)` and swapped `(1.023335, 0.390879)`, `rv4 = sqrt(4/5) = 0.894427` (`|V_5|^2 = 6/5`, ratio `r51/r52 = phi^(-2) = 0.381966` and `phi^2 = 2.618035`): **all `100` `tag_2` roots** (`L, Lbar, d^c, dbar`).
     - `n = 10 + 10 = 20`: `(r51, r52) = (sqrt((5-sqrt(5))/5), sqrt((5+sqrt(5))/5)) = (0.743496, 1.203002)` and swapped `(1.203002, 0.743496)`, `rv4 = 0` (`|V_5|^2 = 2`, ratio `r51/r52 = phi^(-1) = 0.618034` and `phi = 1.618034`): **all `20` `tag_r` roots** (`nu^c/singlet`).
   - **Generations:**
     - In `old_label`, the three generations `1, 2, 3` (and copy `4`) **do NOT separate** on `V_(5,1)` or `phi^n`: all 4 copies scatter across almost the same screen radii (`{1, -1, 4, -4}` hit all 6 radii; `{2, -2, 3, -3}` hit 5 radii).
     - In `tick_frame_label`, `generation` labels the 5-fold count family (`tag_1`, `tag_2`, `tag_r`), NOT three fermionic generations `(e, mu, tau)`. Those three tick-frame families separate 100% cleanly by `|V_5|^2` shell (`0, 4/5, 6/5, 2`) and golden-ratio screen/window ratio `r51 / r52 in {undef, phi^0, phi^(+-1), phi^(+-2)}`. Within a given family (e.g. `tag_1`), the `5` copies sit around a 72-degree pentagon at the same radius.

5. **Where the five `chi` go:**
   - Under `round`: ALL FIVE `chi_1..chi_5` collapse to the single **time-like** point `m = (-1, -1, -1, 0)` (norm `-6`, `T = -3`, `space_tau = (-1/2, -1/2, 1/2)` with `s_perp = 0`, coset `(0, 0)`). Their negatives `-chi_k` collapse to `+(1, 1, 1, 0)` (`ebar`, accounting for the remaining 5 time-like roots).
   - In `V_4`: all five map to `-b/5` (`rv4 = sqrt(6/5) = 1.095445`).
   - On `V_(5,1)` and `V_(5,2)`: they form a regular pentagon of radius `sqrt(2/5) = 0.632456` (`ang51 = 306, 18, 90, 162, 234` deg; `ang52 = 342, 126, 270, 54, 198` deg).
   - In `tick_frame_label`, all 5 are `e^c` (`Q = +1`, `gen = ('1', a, -1)` for `a = 0..4`). In `old_label`, they span `u (gen 4)`, `other_triplet_or_10_6` (x2), `-e (gen -1)`, `leptoquark_3_2`.

## Verdicts on predictions
- **P1 (Gauge roots non-null): Confirmed** in `tick_frame_label` (`0/8` null; `6` gluons at norm `+8`, `T=0`; `2` W at norm `+6`, `T=+-1`). In `old_label`, half (`4/8`) land null.
- **P2 (Leptons vs quarks separated in space along `(1,1,-1)` axis, not time): Confirmed** in `tick_frame_label` (`70/70` leptons have `s_perp = 0`, `150/150` quarks have `s_perp = sqrt(8/3)`, `6/6` gluons have `s_perp = sqrt(8)`; `T` overlaps). Failed in `old_label` (mixed).
- **P3 (Concentric golden-ladder screen rings, separation in `tick_frame_label` vs mixing in `old_label`): Confirmed.** Exact `r51/r52` rungs `{phi^0, phi^(+-1), phi^(+-2)}` separate `tag_1, tag_r, tag_2` cleanly, while `old_label` generations `1..4` mix across radii.
- **P4 (Five chi collapse to `(-1,-1,-1,0)`, norm `-6`, `e^c`, pentagon on screen): Confirmed** on every single field.

## Limits
- Standard reflection order `(4,2,3,5,1,6,7,8,0)` only; `old_label` and `tick_frame_label` SM names are readings of `labels.py`.
- In `tick_frame_label`, `generation` is the tick's 5-fold pattern index (`'1'`, `'2'`, `'r'`), not three physical generations `(e, mu, tau)`.
- Purely static root census (`240` roots); no dynamics or mass derivation.

