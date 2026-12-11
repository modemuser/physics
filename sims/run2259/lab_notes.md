# Run 2259: Base-layer two sides, stream Shannon temperature, and radial 1/r scaling

## Search and prior records
- Searched `src/python/physics/` (`info.py`, `config.py`, `hinge.py`, `gravity.py`, `dictionary.py`) for `WAL-015`, `CRY-858`, `CRY-870`, `CRY-1326`, `CRY-1397`, `CRY-NEW-16`, and `CRY-NEW-17`.
- `CRY-NEW-17` (run 2258) tested `alpha + omega = 1`, `N = alpha/omega`, and observer-side `eps_loc = eps * omega/alpha`, noting that `WAL-015/CRY-870` gave `1/T_c = ln(alpha/omega) = ln N`.
- What is new here: separating the two sides cleanly (`machine` sharp 0/1 stream vs `observer` window statistics with unit `eps`), testing the exact Shannon-slope identity `1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi`, checking negative `T_stream` near a body (`N < 1`, `omega > alpha`, inverted population; noted as a lead, not a result), and measuring radial scaling of `N(r)`, `phi(r)`, `1/T_stream(r)`, `T_stream(r)`, and `eps_loc(r)`.

## Goal
Test across `r in [4, 28]` (continuum `u = M/(2r)` at `M = 0.2` and BCC lattice `u = q * K(r)` at `q = 0.2`) and across window lengths `B in {30, 300, 3000, 30000}`:
1. Exact identity `1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi` and complete invariance of all machine-side quantities under `eps -> 3.7 * eps`.
2. Radial power-law slopes of `1 - N`, `phi`, `-1/T_stream`, `delta_eps_loc = eps_loc - eps`, `T_stream`, and window spread/entropy deficits (`1/4 - alpha*omega`, `1 - h_bit`).
3. Gradient comparison among `V_slope = ln N = -2 phi`, `V_clock = N - 1`, and `V_price_unit = -(eps_loc/eps - 1)`.
4. Finite-window Bernoulli sampling variance and single-window signal-to-noise ratio for `omega - alpha` over `B = 30, 300, 3000, 30000` ticks.

## Predictions (written before running)
- **P1 (Exact identity and two-side separation):** For every `u in (-1, 1)`, `dh_nat/domega = ln(alpha/omega) = ln N = -2 phi` holds to machine precision (FD error `< 1e-9`, algebraic identity `< 1e-14`), flat space (`u = 0`) gives `1/T_stream = 0` (`T_stream = inf`), any body with `u > 0` gives `N < 1`, `omega > alpha`, `phi > 0`, and `T_stream < 0` (inverted population; lead, not a result), and scaling `eps -> 3.7 * eps` changes `eps_loc` by `3.7x` while leaving `alpha`, `omega`, `N`, `phi`, `1/T_stream`, and `T_stream` unchanged.
- **P2 (Which quantities fall as 1/r):** At weak bias (`u = M/(2r) << 1`), `phi = atanh(u) = u + O(u^3)`, `1/T_stream = -2 phi = -2u + O(u^3)`, `1 - N = 2u/(1+u) ~ 2u`, and `delta_eps_loc/eps = 2u/(1-u) ~ 2u` all fall off as `1/r` (log-log slope near `-1` on `r in [8, 28]`), whereas `T_stream = -1/(2 phi) ~ -r/M` grows linearly in magnitude with `r` (log-log slope near `+1`), and spread deficit `1/4 - alpha*omega = u^2/4` plus entropy deficit `1 - h_bit` fall as `1/r^2` (log-log slope near `-2`).
- **P3 (Attraction gradient):** Because `phi(r) ~ u(r) = M/(2r)`, the gradient of `V_slope(r) = ln N(r) = -2 phi(r) ~ -M/r` matches Newton's `-M/r` form to `O(u^3)` (no `u^2` correction, since `atanh(u)` is odd), whereas `N - 1 = -2u + 2u^2 - ...` and `-(eps_loc/eps - 1) = -2u - 2u^2 - ...` carry opposite-sign `O(u^2)` post-Newtonian terms.
- **P4 (Finite-window sampling SNR):** A sharp 0/1 stream sampled over `B` ticks has `Var(omega_hat) = alpha * omega / B`, so resolving a tiny local bit bias `u = omega - alpha` in a single window (`|(omega_hat - alpha_hat) / std(omega_hat - alpha_hat)| > 1`) requires `B > (1 - u^2)/u^2 ~ 1/u^2` (`B = 30` ticks resolves order-`0.2` bias reliably, while `u ~ 0.01` requires `B >> 10^4` ticks or averaging over neighbors).

## Results
Reproduced identically (`diff sims/run2259/out.txt sims/run2259/out.rerun.txt` empty; saved `out.txt`, `results.json`, `two_sides_base_layer.svg`).

1. **Exact identity and strict two-side separation:**
   - Across `u in {-0.30, 0.00, 0.02, 0.10, 0.25, 0.60}`, `1/T_stream = ln(alpha/omega) = ln N = -2 phi` held with max algebraic error `1.110e-16` and max central-difference `dh_nat/domega` error `7.029e-10`.
   - At flat space (`u = 0`, `alpha = omega = 0.5`), `1/T_stream = 0` and `T_stream = inf`.
   - On `hinge.from_counts(6, 9)` (`alpha = 0.4000`, `omega = 0.6000`, `N = 2/3`), `1/T_stream = -2 phi = -0.405465` and `T_stream = -2.466303 < 0` (inverted population; noted as a lead, not a result).
   - Overriding `eps` from `1.0` to `3.7` scaled observer-side `eps_loc` by `3.7x` while leaving machine-side `alpha`, `omega`, `N`, `phi`, and `1/T_stream` unchanged (`max diff = 0.000e+00`).

2. **Radial scaling across `r in [8, 28]` (`M = 0.2` continuum and `q = 0.2` BCC):**
   - `1 - N`: slope `-0.9932` (continuum), `-0.9898` (BCC).
   - `phi`: slope `-1.0000` (continuum), `-0.9941` (BCC).
   - `-1/T_stream = -ln N = 2 phi`: slope `-1.0000` (continuum), `-0.9941` (BCC).
   - `delta_eps_loc = eps_loc - eps`: slope `-1.0069` (continuum), `-0.9984` (BCC).
   - `|T_stream| = 1 / (2 phi)`: slope `+1.0000` (continuum), `+0.9941` (BCC) (grows linearly as `-r/M`, negative near a body).
   - Window spread deficit `1/4 - alpha*omega` and entropy deficit `1 - h_bit`: slope `-2.0000` (continuum), `-1.9882` (BCC).

3. **Gradient comparison (`M = 0.2` continuum):**
   - At `r = 4`, `V_slope / (-M/r) = 1.000208`, `V_clock / (-M/r) = 0.975610`, and `V_price / (-M/r) = 1.025641`; at `r = 28`, `1.000004`, `0.996441`, `1.003584`.
   - Because `V_slope = ln N = -2 phi = -2 atanh(u)` is purely odd in `u`, it has no `O(u^2)` term (`1 + u^2/3 + ...`), whereas `V_clock = N - 1` and `V_price = -(eps_loc/eps - 1)` carry opposite-sign `O(u^2)` terms (`+2u^2` vs `-2u^2`).

4. **Sharp 0/1 stream sampling over `B` ticks (4000 windows each):**
   - Empirical window means and variances `Var(omega_hat)` matched exact `alpha * omega / B` across `B in {30, 300, 3000, 30000}` (`u = 0.2` gives `SNR = 1.118` exact / `1.107` empirical at `B = 30`; `r = 4, u = 0.025` reaches `SNR = 1.370` at `B = 3000`; `r = 10, u = 0.01` reaches `SNR = 1.732` at `B = 30000`; `r = 28, u = 0.00357` still has `SNR = 0.619` at `B = 30000`).

## Verdicts on predictions
- **P1 confirmed:** Exact `1/T_stream = dh_nat/domega = ln N = -2 phi` (`max_id_err = 1.110e-16`), `T_stream = inf` at flat space, `T_stream < 0` near a body, and `0.000e+00` machine sensitivity to `eps`.
- **P2 confirmed:** `1 - N`, `phi`, `-1/T_stream`, and `delta_eps_loc` all fall as `~1/r`; `T_stream` grows linearly as `-r`; `1/4 - alpha*omega` and `1 - h_bit` fall as `~1/r^2`.
- **P3 confirmed:** `V_slope = ln N = -2 phi` matches `-M/r` without an `O(u^2)` shift (`+0.02%` at `r = 4`), bracketed on opposite sides by `N - 1` (`-2.44%`) and `-(eps_loc/eps - 1)` (`+2.56%`).
- **P4 confirmed:** Single-window bit-bias SNR equals `|u| * sqrt(B / (1 - u^2))`, so `B = 30` resolves `u ~ 0.2` (`SNR = 1.12`) while weak fields (`u <= 0.01`) need `B >= 10^4` ticks per single site.

## Limits
- Negative `T_stream < 0` near a body (`N < 1`, `omega > alpha`, inverted population) is recorded strictly as a lead/interpretation of `config.py`, not as a derived thermal result.
- Radial field `u(r)` uses the harmonic scalar profile from `CRY-NEW-17` as an interpretation in `config.py`; full Einstein field equations for `u(r)` remain outside this check.

