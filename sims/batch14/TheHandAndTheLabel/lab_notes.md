# Run B5: TheHandAndTheLabel

## Search Before Compute
Ran both required searches prior to writing or running `run.py`:
1. `.venv/bin/python scripts/registry.py find "hand" "spinor"` & `scripts/seen.py "hand" "spinor"`:
   - Found `BOT-102` (each half is a chiral quaternion $\chi$; static $\chi$ is its square), `BOT-369`, `MAT-155`, `CRY-1055` (`matter` is the half-spinor of one $SO(16)$ with axes $5+3 = SO(10) \times SO(6)$; no $D_4 \times D_4$ splits it into hands; the turn keeps no $D_8$ or $D_4 \times D_4$).
2. `.venv/bin/python scripts/registry.py find "mirror" "inversion"` & `scripts/seen.py "mirror" "inversion"`:
   - Found `BOT-368`, `QUA-143` (fixed-order 3D walk keeps `Pi K_j` and `Gam`, breaks `P, C, T, CPT` at cubic order), `CRY-1107` / `sims/run1863` (`C = P = X16` on the folded E12 3D walk; wait: C2 + A6 also established that among the 30 `c b = -b` turn inverters, 15 `k` even flip `T3` and 15 `k` odd keep `T3`), `CRY-1029` / `sims/run1848` (E16 = E8 + `L_8` eight null links, folded to E12 via `theta_{j+4} = -theta_j`).

## Pre-Registered Predictions
- **P1 (a) E16 8-link walk:** On the unfolded 8-link scattering walk `U_scat8(g; theta) = diag(e^{i g theta_j}) S_8` (or with `Rev` exchanging links `j <-> j+4`), `g -> -g` equals `theta -> -theta` (`th_inv`). In the unfolded 8-phase walk without `theta_{j+4} = -theta_j`, `Rev` exchanges `theta_j <-> theta_{j+4}` (`!= -theta_j`), so `Rev` no longer implements spatial inversion `theta -> -theta` unless restricted to the fold `theta_{j+4} = -theta_j`. If the two-hand 16-wire step uses the lagged partner `U_R'(g; theta) = Pi U_L(g; theta)^-1 Pi^T = T1 U_L(-g; theta) T1^T` (with an 8-link coin / unitary hop matrix), `X16` still exchanges `g <-> -g` (trivial `C = P` when `g` and `theta` only appear as product `g * theta`).
- **P2 (b) E12 tick-walk (`det = -1` in `S_4` vs turn inverter `c b = -b` on `240 x 4`):** On the 4 tetrahedral links `s_1..s_4` (`S_4`, 12 `det = +1` proper rotations, 12 `det = -1` improper reflections/rotoinversions acting in `O(3) \ SO(3)`), no element of `S_4` equals `-I_3` (`q -> -q` requires `Rev` on 8 wires, not `S_4` on 4). On `240 x 4`, pairing `sigma in S_4` (`det = -1`, e.g. transpositions reversing one tetrahedral plane) with `c in I` (`c b = -b`, 30 inverters): only the **15 even-k** (`c gamma = -gamma`) flip `(Q, T3, Y_A, col)` on all 240 roots while the **15 odd-k** (`c gamma = +gamma`) keep `T3` and flip only `126/240` `Q`; and none of `(sigma, c)` acts as spatial inversion `q -> -q` on all directions at once.
- **P3 (c) 16-wire half-spinors vs `M_+, M_-` and put-ins:** The `16` wires of the walk (`8` left + `8` right null-link amplitudes of `E16` / folded `E12`) live in the link vector space, NOT the `128`-root half-spinor (`64 M_+ + 64 M_-`) of `D_8 subset E_8`. Assigning left/right wires of the walk to `M_+` vs `M_-` (and conjugating `U_R` by `S_8`, using `T_1`, etc.) are all explicit put-ins, and even with the lag, `C = P` still fails to isolate left-handed weak doublets (`T_3 != 0` only on left hand).

## Put-ins Audited
- E16 8-link coin `S_8 = J/4 - I` and fold `theta_{j+4} = -theta_j`.
- Link-permutation `S_4` on tetrahedral vectors `{n_1..n_4}` and choice of conjugation `c`.
- Identification of 16 walk wires `(8_L, 8_R)` with `(M_+, M_-)` and weak doublet labels.
