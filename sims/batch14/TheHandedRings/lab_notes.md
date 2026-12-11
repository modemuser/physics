# Run B13: TheHandedRings

## Search Before Compute
Ran both required searches prior to writing or running `run.py` (logged in `steps/841` & `steps/842`):
1. `.venv/bin/python scripts/registry.py find "gluon" "singlet" "displacement"` (`steps/841`) & `scripts/seen.py "gluon" "singlet" "handed"` (`steps/842`):
   - Found **`CRY-1113`** (`run 1869`): all `23` `W`-rings are `P` (palindromic, `16` P-only = `f != 0`), `N` (anti-palindromic, `6` N-only = `f = 0`, the `4` singlet rings of length `5` + `2` gluon rings of length `3`), or both (`W` ring of length `2`).
   - Same-`chi` rule leaves the `6` handed rings (`f = 0`, gluons + singlets) massless without a mass shell.

## Pre-Registered Predictions
1. **P1 (`f = 0` vs handed rings in `W`, `H`, and all `256` orientations):**
   - For any `W`-ring of length `L`, if `g_{L-1-t} = -g_t` (up to cyclic shift), then summing over the ring gives `-f/30 * L = sum g_t = 0 => f = 0` automatically! The nontrivial converse from `CRY-1113` (`f = 0` on `6/7` zero-mean rings is `N-only`, plus `L = 2` is both `P` and `N`) holds for Reading A (`W`).
   - For **Reading B (`H`-rings with `alpha_2` vs `theta`)** and across **all `256` orientations of `W_ord`**:
     - With `theta`, `W_ord` in ALL `256` orders is conjugate to `W` (or wait: `theta` is fixed while `W_ord` varies! Only the conjugate pairs keep the exact same 23 ring multiset — wait: in `CRY-967` all `256` orders share ring lengths `[2, 3x2, 5x5, 6x2, 10x4, 15x6, 30x2]` and `f = <alpha, b_ord>` histogram `[5,6,15,20,30,30,28,30,30,20,15,6,5]`, AND `g_t = <W_ord^{t+1} r, theta>` STILL uses `theta`, wait: is `theta` always one of the `W_ord`? Yes! Because `s_theta` is ALWAYS in the product! So in ALL `256` orientations, `6` of the `7` `f = 0` rings (`4` of length `5` + `2` of length `3`) are `N-only` (`chi_cub != 0`), while `1` of length `2` is `P & N` (`chi_cub = 0`), and all `16` `f != 0` rings are `P-only`! Wait — let's check all `256`!).
     - Under `H` (`H_0`, closing root `alpha_2`): does `(H_0, theta)` or `(H_0, alpha_2)` give the same `6` `N-only` rings, OR does `H_0` with `theta` break `sum g_t = 0 <=> f_H = 0`?! Check explicitly! (Under `H_0` with `alpha_2`, `CRY-1113` says sequences are alternating or zero: 0 handed rings! What about `H_0` with `theta` or `H_0`'s own `g_t`? Since `H_0` is `g_0 W g_0^-1`, if we push `theta` by `g_0`, `theta_H = g_0 theta` reproduces `W`'s `6` `N-only` rings, which ARE `6` old-label rings — NOT necessarily Reading B's gluons/singlets!).
2. **P2 (Walk dynamics & MSD per day vs length-2 light ring):**
   - For a `(+,-,0,0,0)` length-`5` singlet ring (`f = 0`, sum `g_t = 0`), any walker takes one lattice hop along `+q` and one back along `-q` per 5-tick ring cycle (`6` cycles per 30-tick day!). Because `[F_a, F_b] != 0` (`A(g_t q)` non-Abelian ordering!), even though `sum g_t = 0` forces `v_group(q=0) = 0`, at finite `q != 0` or finite mass `m`: does the **MSD per day** `<x^2(T)> / T` scale as **`T` (ballistic, massless dispersion `E(q) = O(|q|^2)`? Wait: if `E(q) ~ q^2` -> dispersive `MSD ~ T^2`?! Wait: at `q -> 0`, if group velocity `d omega / d q = 0` identically, `omega(q) = m + c q^2` gives Schrodinger/parabolic dispersion whose wavepacket spreads ballistically at `MSD ~ <v^2> T^2` for any initial wavepacket, OR with zero velocity at `q = 0` vs nonzero `q`!)** Compare directly the exact `MSD(T)` and `E(q)` dispersion of:
     - Length-`5` singlet `(+, -, 0, 0, 0)` ring (`f = 0`),
     - Length-`3` gluon `(+, 0, -)` ring (`f = 0`),
     - Length-`2` `W`-boson `(+, -)` ring (`f = 0`),
     at both `m = 0` and `m = 0.3` (using both lagged & same-handedness walk)!

## Put-ins
- `23` `W`-rings (`g_t` along `theta`), `H_0`-rings, all `256` orientations of `W_ord`, 16-component lagged walk `W_lag(q; g)`.
