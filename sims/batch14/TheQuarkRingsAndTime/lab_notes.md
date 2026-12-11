# Run B12: TheQuarkRingsAndTime

## Search Before Compute
Ran both required searches prior to writing or running `run.py` (logged in `steps/839` & `steps/840`):
1. `.venv/bin/python scripts/registry.py find "quark" "time" "cry-1130"` & `scripts/seen.py "unitary" "intertwine" "ring"`:
   - Found **`CRY-1113`** (`run 1869`, Batch 13/14 open note): states `T` and `CPT` per day fail without a shift on rings `6, 7, 10, 11, 16, 18`, that a **shift of the day's origin repairs `10, 11, 16, 18`** and NOT `6, 7` (`Q, Qbar`, length `30`, commutator `0.38` unshifted / `0.35` shifted), while the spectra of `Day(q)` and `Day(q)^{-1}` agree on all 23 rings (`4e-16` turns); AND explicitly notes the discrepancy with **`CRY-1130`** ("no momentum-independent repair by a shift on rings `10, 11, 16, 18`").
   - Found `CRY-1107` (C, P, T on the lagged step; corrected in `CRY-1113`), `CRY-644` (Higgs crossing), `QUA-142` (three mirrors time reversal).

## Pre-Registered Predictions
1. **P1 (Momentum-dependent unitary `Z(q)` intertwining `Day(q)` with `Day(q)^{-1}` on Rings `6` and `7`):**
   - Because `Day(q)` and `Day(q)^{-1}` are unitary and **isospectral** (`4e-16`) at every momentum `q` across all 23 rings, a unitary intertwiner `Z(q)` (`Z(q) Day(q) Z(q)^dag = Day(q)^{-1}` or `K`: `Z(q) Day(q)^* Z(q)^dag = Day(q)^{-1}` for antiunitary `T = Z(q) K`, wait: check BOTH unitary `Z(q) Day(q) = Day(q)^{-1} Z(q)` AND antiunitary `Z(q) conj(Day(q)) = Day(q)^{-1} Z(q)`!) MUST exist pointwise at each `q` (spectral theorem).
   - **Prediction**: On the `16 x 16` lagged walk (`L = 30`), since `Day(q)` has degree `<= 30` in the lattice hops `e^{+-i q_x}, e^{+-i q_y}, e^{+-i q_z}`, ANY exact rational/Laurent-polynomial intertwiner `Z(q)` (if one exists without denominators) will likely require degree `>= 2` or `>= 4` in the hops (since degree-`0` fails at `0.35..0.38`), OR no small-degree polynomial unitary `Z(q)` exists at all because eigenvalues vary analytically and eigenvectors pick up nontrivial Chern/ winding obstructions around degeneracies (check degrees `d = 0, 1, 2, 3, 4` by exact linear algebra on Fourier modes `e^{i n . q}`!).
2. **P2 (Is the obstruction the `±2` bits from `±theta`'s neighbours on Rings `6, 7`?):**
   - On rings `6` and `7` (`Q`, `Qbar`, `L = 30`), the bit sequence `g_t = <W^{t+1} r, theta>` contains **`±2` entries** (specifically where `W^{t+1} r` hits `±theta`, `C(0) = 19`? Wait: check `g_t` values on all 23 rings! Earlier B8 showed rings `6, 7` have `g_t` with `C(0) = 19`, and `2` entries of magnitude `2`!). Compare with replacing the `±2` bit with `±1` or `0`, or removing the shift/lag on `±2`: if flattening `±2 -> ±1` immediately restores a momentum-independent `T`, then the `±2` bits ARE the exact obstruction!
3. **P3 (Reconciling `run 1869` vs `CRY-1130` on Rings `10, 11, 16, 18`):**
   - Look! Either:
     - `run 1869` checked `Z(q) = const` using a **single** shifted day operator `Day^{(s)}` against `(Day^{(s)})^{-1}` (`T` symmetry of the shifted product), OR checked `Z Day(q) = Day(q)^{-1} Z` (`T`-unitary vs `T`-antiunitary `Z conj(Day(q)) = Day(q)^{-1} Z`), OR
     - `CRY-1130` tested a fixed `Z_0` (e.g. `C` or `T` without optimizing over all constant `16 x 16` unitaries) OR checked `shift_a != shift_b`! Testing BOTH unitary (`Z D Z^dag = D^{-1}`) and antiunitary (`Z D^* Z^dag = D^{-1}`) constant intertwiners across ALL `30` origin shifts `s = 0..29` on all 23 rings will resolve `run 1869` vs `CRY-1130` with zero ambiguity!

## Put-ins
- `23` `W`-rings and their gain sequences `g_t`, lagged walk step `W_lag(q; g) = X_16 M(m) Rev D_t(q) ...` from `sims/run1869/run.py` / `sims/batch14/AnIsotropicLag/run.py`.
