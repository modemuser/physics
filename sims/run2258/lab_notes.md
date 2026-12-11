# Run 2258: Base-layer field (alpha, omega), local bit price eps_loc = eps * omega / alpha, and gradient attraction

## Search before writing
- `python3 scripts/registry.py find "alpha" "omega" "body" "gradient" "1/r" "Tolman"`

Earlier records:
- `CRY-188` & `CRY-736` (`gravity.py`, `hinge.py`): at every place `u(rho) = M / (2 rho)` splits the local tick shares `alpha = (1 - u)/2`, `omega = (1 + u)/2` (`alpha + omega = 1`), giving clock `N = alpha / omega = (1 - u)/(1 + u)` and Newton acceleration `-grad N ~ M / rho^2`.
- `CRY-858`, `CRY-111` (`H-100`), `CRY-NEW-16`: the single exchange rate surviving the audit is the Tolman-redshifted local bit price `eps_loc = eps * (omega / alpha) = eps / N`.
- What is NEW here: putting `(alpha, omega)` directly into `config` as the base layer below the balls (`flat`, `harmonic_continuum`, `harmonic_bcc`), computing `eps_loc(r) = eps * omega(r)/alpha(r)` around a source (a proton writing bits), checking whether `-H * grad(eps_loc)` yields a `1/r` potential without putting in `-g K(r)`, and examining where signs, second-order corrections, and particle universality differ from Coulomb attraction.

## Goal
1. Evaluate `(alpha, omega)`, `N = alpha/omega`, and `eps_loc(r) = eps * omega/alpha` across radial shells `r in [4, 28]` for both `harmonic_continuum` (`u = M / (2 r)`) and `harmonic_bcc` (`u = q * K(r)`).
2. Compare the gradient potential `V_free(r) = -H_p * (eps_loc(r) - eps)` (and `V_write = +H_p * (eps_loc(r) - eps)`) against `gravity.py`'s clock potential `V_grav = N - 1 = -2 u / (1 + u)` and against `-g K(r)`.
3. Test universality across screen particles (`electron` `log2(5)`, `proton` `log2(5)`, `neutrino` `log2(20)`, `W` `0.0`).
4. Run `atom.net_atom(potential='base_layer')` at `L = 64` with `q = 0.2, eps = 1.0` and compare bound shell spectrum with `kernel`.

## Predictions (written BEFORE running `run.py`)
- **P1 (`eps_loc(r) - eps` falls as `+1/r` for harmonic `u(r)`):** Because `eps_loc - eps = eps * 2 u / (1 - u) = 2 eps u + 2 eps u^2 + ...`, if a body produces a 3D harmonic share excess `u(rho) = M / (2 rho)` (or `u = q K(r)` on the BCC net), then `delta_eps_loc` falls as `+1/r` (`eps M / rho` in continuum, `2 eps q / (pi r)` on BCC, log-log slope `-1.0`).
- **P2 (Sign split and short-range deviation from gravity `N - 1`):** Direct bit-writing cost `+H_p (eps_loc - eps)` rises near the source (`+1/r`, repulsive), whereas the entropic free-energy change `V_free = -H_p (eps_loc - eps) = -2 H_p eps u / (1 - u)` falls as `-1/r` (attractive). Unlike `gravity.py`'s `N - 1 = -2 u / (1 + u)` (which softens at short distance via `-2 u^2`), `V_free` diverges at the horizon `alpha -> 0` (`u -> 1`) with an **opposite** `+2 u^2` enhancement (`2u/(1-u) > 2u/(1+u)`).
- **P3 (Structural catch, reported plainly): universality and origin of `1/r`:**
  1. Both `u(r) > 0` and phase count `H_p = log2(|fibre|) >= 0` are unsigned scalars, so `V_free` attracts `electron`, `positron` (`e^c`), and `neutrino` (`nu^c/singlet`, ratio `H_nu / H_e = log2(20)/log2(5) = 1.861353`) alike, while leaving `W` (`0` phase bits) untouched. That matches gravity-like universality, not signed electric attraction (charge sign is not yet carried by `u` or `H_p`).
  2. Furthermore, the `1/r` radial law enters through the 3D harmonic equation `Delta u = 0` (`u = M/(2r)` or `q K(r)`), i.e. 3D flux conservation of written bits, not from the `A_4` fibre combinatorics alone.
- **P4 (`atom.net_atom(potential='base_layer')` spectrum):** At `q = 0.2, eps = 1.0`, the leading coupling `g_eff = 2 log2(5) * eps * q = 0.928771` (`> pi/4 = 0.7854`) yields `1; 1 + 3; 1 + 3 + ...` hydrogen-like net shells with deepened `1s` relative to `a_B = 4` `kernel` (`E_1s / E1c > 1.5014`).

## Results (from `out.txt`, `results.json`)

1. **Base-layer clock agreement with `gravity.py`:** `max |N_info - N_grav| = 1.11e-16` across `r in [4, 28]` for `u = M / (2 r)` (`M = 0.2`).

2. **Radial scaling (`eps = 1.0`, fit over `r >= 8`):**
   - Continuum `u = M / (2 r)` (`M = 0.2`):
     - `delta_eps_loc = eps_loc - eps`: log-log slope `-1.0069`, prefactor `0.20525` (`asymp eps M = 0.2`).
     - `V_free = -H_e (eps_loc - eps)`: log-log slope `-1.0069`, prefactor `0.47658` (`asymp H_e eps M = 0.46439`).
   - BCC `u = q * K(r)` (`q = 0.2`, `u(0) = 0.139321 < 1`):
     - `delta_eps_loc` slope `-0.99841`, `V_free` slope `-0.99841`, leading coupling `g_eff = 2 log2(5) eps q = 0.928771`.
     - At `r = 4`: `V_free = -0.073021` vs `gravity` unit clock `H_e * (N - 1) = -0.070794` (`|V_free|` is larger at short distance because `2 u / (1 - u) > 2 u / (1 + u)`).

3. **Particle universality on the base layer (`BCC`, `q = 0.2`, `r = 4`):**
   - `electron` (`ebar`, `H = 2.321928 bits`): `V_free(4) = -0.073021`, `V_write(4) = +0.073021`.
   - `proton` (`5` ground phases, `H = 2.321928 bits`): `V_free(4) = -0.073021`, `V_write(4) = +0.073021`.
   - `neutrino` (`nu^c/singlet`, `H = 4.321928 bits`): `V_free(4) = -0.135917`, `V_write(4) = +0.135917` (ratio `nu / e = 1.861353`).
   - `W` (`0` phase bits): `V_free(4) = 0.0`, `V_write(4) = 0.0`.

4. **`atom.net_atom(potential='base_layer')` at `L = 64` (`q = 0.2, eps = 1.0`):**
   - `kernel` (`E / E1c`): `[(1.5014, 1), (0.3357, 1), (0.2416, 3), (0.1453, 1), (0.1253, 2)]`.
   - `base_layer` (`E / E1c`): `[(3.0121, 1), (0.4701, 1), (0.2547, 3), (0.2018, 1), (0.1307, 2)]` (`raw E`: `[(-0.131632, 1), (-0.020545, 1), (-0.011129, 3), (-0.00882, 1), (-0.005714, 2)]`).

## Verdicts on predictions
- **P1 (`delta_eps_loc` falls as `+1/r` for harmonic `u(r)`): Confirmed** (continuum slope `-1.0069`, BCC slope `-0.99841`).
- **P2 (Sign split `+H delta_eps_loc` vs `-H delta_eps_loc` and `+2 u^2` enhancement over `N - 1`): Confirmed** (`-0.073021` vs `-0.070794` at `r = 4`).
- **P3 (Universality across `e^-`, `p`, `nu` with `nu/e = 1.861353` and `1/r` tracing to harmonic `u`): Confirmed.**
- **P4 (`base_layer` net shells `1; 1 + 3` with deepened `1s` over `kernel`): Confirmed** (`3.0121` vs `1.5014`).

## Limits
- `eps_loc(r)` falls as `1/r` IF and ONLY IF the base-layer excess `u(r)` around the body is 3D harmonic (`u = M/(2r)` or `q * K(r)`): that shifts the `1/r` law down to bit-flux conservation (`Delta u = 0` outside the body), rather than deriving `1/r` from local `A_4` combinatorics alone.
- Because `u > 0` and `H_p >= 0` are unsigned, `-H_p delta_eps_loc` behaves like gravity (universal attraction on `e^-`, `e^+`, and `nu` alike), not signed electromagnetism (`e^-` vs `e^+`). Distinguishing electric charge from gravity requires a signed coupling to `(alpha, omega)` or `V_4`.
- Evaluated at put-in `source_strength = 0.2` and given `eps = 1.0` on an `L = 64` BCC box; not in Lean.

