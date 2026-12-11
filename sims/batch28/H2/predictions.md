# H2 Predictions (written before running `sims/batch28/H2/run.py`)

We recompute exact pairings with the Z's direction `z = (5/8) t + b/16` (`|z|^2 = 5/16`, `<z, q> = 0` at `sin^2 theta_W = 3/8`) and weak isospin/hypercharge counts across ALL five readings/accounting rules in the record:

1. **Older labels (`physics.labels.old_label`, 4 generations of 16):**
   - Exactly **4** left-handed neutrino roots (`nu` in copies `1, 2, 3, 4`) pair with `z` at `+1/2` (and `4` antineutrinos at `-1/2`), with `T3 = +1/2, Y = -1/2, Q = 0`.
   - Plus **6** neutral colourless `L/Lbar`-class Higgs-type roots (`10 - 4` in `.L`) also pair at `+1/2` (`6` at `-1/2`) in the algebra, for `10` total neutral doublet `.L` roots (`T3 = +1/2, Y = -1/2`), whereas the older labels separate 4 `nu` from 6 `H`.
   - Every generation's neutrino couples identically to `z` (`+1/2`), so without a fourth neutrino mass `> M_Z/2`, `N_nu = 4` (contradicted against `N_nu = 2.9963 +- 0.0074` by `~136 sigma`).

2. **Tick's-frame labels (`physics.labels.tick_frame_label`, no further split):**
   - All **10** `.L` neutral roots (every pair `{i, j} ⊂ {1,2,3,4,X}`, `i < j`) sit identically in `(E, Q) = (15, 15)` with `T3 = +1/2, Y = -1/2, Q = 0` and `<r, z> = +1/2` (and all 10 opposites `.Lbar` have `-1/2`).
   - Meanwhile the **20** movers (`nu^c/singlet`, `(E,Q) = (18,12)`) ALL have `T3 = 0, Y = 0, Q = 0` and `<m, z> = 0` (sterile to both `Z` and `W`).
   - Counting all `10` light neutral doublet states against the Z width gives `N_nu = 10` (`~946 sigma` off unless 7 of the 10 are heavy or inert).

3. **Reading `CRY-1627` ("one slot": 1 Higgs root `h` + 3 disjoint neutrinos + 6 sharing a place):**
   - Fixing ONE neutral doublet root `h` on `{4, X}` (or any pair `{a, b}`) as the Higgs slot splits the 10 `.L` neutral roots into:
     - `1` Higgs slot (`{4, X}`),
     - **3** disjoint `.L` pairs (`{1,2}, {1,3}, {2,3}`, the `3` pairs inside the remaining 3 places `{1,2,3}`), each joining an `e^c_k` on `{1,2,3}` to an `L_b` via `e^c_k + L_b + h = 0`? Wait — test in `run.py` whether the `3` *disjoint* pairs join `e^c` via `h` OR whether the `3` *disjoint* from `{4,X}` are the ones with zero mass / mass matrix! Careful: `CRY-1627` says `e^c_k + L_b + a = 0` iff the pairs of `a` and `b` are DISJOINT! So when `a` is `{4, X}` (generation 4's pair!), `e^c_k + L_b + a = 0` connects `L_b` on `{1,2}, {1,3}, {2,3}` (`b` disjoint from `a`!) to `e^c_k` on `{1,2,3}` — giving `3` charged-lepton mass joins! Meanwhile ALL **10** `.L` roots still have `<r, z> = +1/2` in the algebra (`3` disjoint + `6` sharing one place + `1` Higgs slot): choosing one slot for Higgs does NOT eliminate the `Z` pairing of the other `6 + 1` neutral doublets unless those `7` neutral scalars/fermions get mass `> M_Z/2`!

4. **Reading `CRY-1632` (two lifted mirrors `1~2, 3~4`, keeping 3 generations `1~2, 3~4, X` from 5 places):**
   - Wait: two mirrors identify places `1~2` and `3~4`. Under `n_{12}` and `n_{34}`, let's check BOTH possibilities carefully before running:
     - How many neutral `.L` doublet pairs survive/diagonalize among `{1,2,3,4,X}`? There are `10` `.L` roots (`1` fixed at `+1` on `{1,2}`, `1` fixed at `+1` on `{3,4}`, `4` on `{1,2}×{3,4}` [mixed by `n`], `2` on `{1,2}×{X}`, `2` on `{3,4}×{X}`): projecting `(n_{12} = +1)` or taking one sector `(+i, -i)` keeps fewer roots (`5` kept doublet pairs in `CRY-1632`: look at `CRY-1632` item (3): *"neutral: 2 of 5 kept doublet members without mass"*!). Let's verify exact Z pairings of those `5` kept doublet members AND see whether `3` massive + `2` massless gives `N_nu = 2` (or `5` if all light)!

5. **Reading `CRY-1576` Candidate (b) ("four frames as one body"):**
   - All 4 copies share one 4-frame body: literal body count gives `1` light neutrino (way below `2.9963`), while root-space count remains `4` (`old`) or `10` (`tick`).

No reading cleanly derives `N_nu = 3` from zero inputs without an uncomputed mass threshold (> `M_Z / 2` for the excess states).
