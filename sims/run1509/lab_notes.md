# Run 1509 Lab Notes: Observer-centered mirror, co-moving step, and discrete elastic scattering in E10

Date: 28 Nov 2026
Status: Completed (`python3 sims/run1509/run.py`, 3.606s, exact integers and Fractions in `sims/run1509/results.json`).
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/days.py`, and `notes/atlas-stack-web/energy-and-label-drift.md`, `eleven-nodes-and-step.md`, `motion-read-off.md`, `level-two-and-body-kinds.md`).

## Searched first (copied from coordinator brief)

1. `"Heisenberg Clifford imaginary multiplicity Peterson node six"`: CRY-282.
2. `"two ninths Lehmer reduced mass inside vector co-moving"`: CRY-285 (co-moving `x_rel = x - L*x_0` fixes all 8 labels under shifts and days and is additive in meetings; raw `s_10` breaks `x_rel`, while `mirror(p(x_0))` keeps `x_rel` invariant), CRY-266, CRY-269, CRY-272.

## What is put in

- E8 in Bourbaki node order (`tower/e8.py`), closing node 9 on node 8, and tenth node 10 on node 9 (`tower/stack.py`).
- Web coordinates `(x, L, f)`: `x` is the 8-component E8 part (`xpart`), `L` is the level (`v[9]`), `f` is the frame (`v[8] - v[9]`), half-square `h(x) = pair8(x, x) / 2`, web form `pair10(v, w) = pair8(x_v, x_w) - L_v f_w - f_v L_w`, and `M^2 = -form = 2 L f - pair8(x, x)`.
- Observer place `p(x_0) = (x_0, 1, h(x_0) - 1)` (square `+2`, E10 root for every `x_0 in E8`) and stack shift `T_{x_0}(x, L, f) = (x + L x_0, L, f + pair8(x, x_0) + L h(x_0))`.
- Observer-centered tenth mirror `s_{p(x_0)} = mirror_root(p(x_0)) = T_{x_0} * s_10 * T_{-x_0}`.
- Bipartite F-first nine-mirror turn `T9 = G_9 * F_9` (`F_9 = {2, 3, 5, 7, 9}`, `G_9 = {1, 4, 6, 8}`, 1-based) with `T9^30 = T_{T_bip}` where `T_bip = (1, 0, 0, 3, 0, 2, 0, 1)`.
- Observer-centered steps:
  - `T10_left(x_0) = s_{p(x_0)} * G_9 * F_9 = s_{p(x_0)} * T9`
  - `T10_right(x_0) = G_9 * s_{p(x_0)} * F_9`
  - `T10_conj(x_0) = T_{x_0} * T10 * T_{-x_0}` (for comparison)
  - `D10(x_0) = s_{p(x_0)} * T9^30`
  tested at `x_0 = 0`, `a_e` (copy-1 electron root `e8.ROOTS[70]`), `a_u` (copy-1 up quark root `e8.ROOTS[60]`), `x_{h=2}` (matter-sign half-point `(0, 1, 0, 0, 1, 0, 0, 0)`), and `T_bip`, plus a full 240-root census of `T10_left(r)`.
- Standard-model charge readings (`tower/charges.py`, `tower/standard_model.py`: `colour`, `T3`, `hyper_A`, `electric = Q`, and member/class names) and rest-frame kinematics (`motion-read-off.md`: `v^2 = 1 - (B1^2)(B2^2)/(B1 . B2)^2`).

## Pre-run Predictions

1. **P1 (Algebra of `s_{p(x_0)}` and conjugation of `D10(x_0)`):**
   For every `x_0 in E8`, `s_{p(x_0)} = T_{x_0} * s_10 * T_{-x_0}` holds as a 10x10 matrix identity, preserves `x_rel = x - L x_0`, and swaps `L <-> f_rel = f - pair8(x, x_0) + L h(x_0)`. Because stack shifts `T_u` and `T_v` commute (`T_u T_v = T_{u+v}`) and `T9^30 = T_{T_bip}`, `D10(x_0) = s_{p(x_0)} * T9^30` is strictly equal to `T_{x_0} * D10 * T_{-x_0}`, so `charpoly(D10(x_0))` will equal `(t - 1)^7 (t + 1) (t^2 - 17 t + 1)` with stretch `lambda_D10 ~ 16.94097` for all `x_0`.

2. **P2 (`T10(x_0)` spectrum depends on `x_0`):**
   Because `T9` rotates `x_rel` by `W` (`W x_0 != x_0` outside `span(T_bip)`), `T10_left(x_0)` and `T10_right(x_0)` are NOT conjugate to `T10` at `x_0 = a_e`, `a_u`, `x_{h=2}` and WILL have different characteristic polynomials and stretch factors from Lehmer (`1.17628`), whereas `T10_conj(x_0)` and `T10_left(T_bip)` will keep Lehmer's polynomial.

3. **P3 (Discrete Compton scattering `B + gamma -> B' + gamma'` for `B = (0, 1, 1)`):**
   All 240 `a' in ROOTS` yield valid `B' = (a - a', 1, h(a - a') + 1)` (`M'^2 = 2`) and `gamma' = (a', 0, m - h(a - a'))`, partitioned by `pair8(a, a') in {2, 1, 0, -1, -2}` (`1, 56, 126, 56, 1`), with `Delta f = h(a - a') = 2(1 - cos(theta_8)) in {0..4}` and `v'^2 = h(4 + h)/(2 + h)^2 in {0, 5/9, 3/4, 21/25, 8/9}`. Forward-time (`m' >= 1`) counts for `m = 1..5`: `1, 57, 183, 239, 240`.

4. **P4 (SM species transitions in Compton scattering off `B = (r_e, 1, 2)`):**
   `x' = r_e + a - a'` gives `h(x') = 1` (`Delta f = 0`, single root place) for `1` choice when `a = r_e`, `56` (+ `1` at `h = 0`) when `pair8(r_e, a) = -1`, `240` when `a = -r_e`, and at least `14` or `16` when `pair8(r_e, a) = 0`.

5. **P5 (Body-kind flip in Compton scattering off `B = (0, 2, 1)` and `B = (x_{h=2}, 2, 2)`):**
   For `B = (0, 2, 1)` (`L = 2, M^2 = 4`), `h(a - a')` must be even, allowing `128` of `240` roots (`1` at `h = 0` first kind, `1` at `h = 4` first kind, `126` at `h = 2` flipping to second kind). For `B = (x_{h=2}, 2, 2)`, `112` or `128` roots are allowed, `x' = 0` occurs for `a = -r_1, a' = r_2`, and `x'` leaves the matter-sign coset for `a' != +-a`.

6. **P6 (Two-body elastic scattering `M1^2 = M2^2 = 2`):**
   `v^2 = h(h + 4)/(h + 2)^2` (`5/9, 3/4, 21/25, 8/9` for `h = 1..4`). Elastic channels (`h_1' + h_2' = h`, `pair8(x_1', x_2') = 0`): `2/1` (ordered/unordered, `0` nontrivial) at `h = 1`; `16/8` (`7` nontrivial) at `h = 2`; `> 50` ordered at `h = 3`; different counts on the two `h = 4` orbits.

7. **P7 (Two-body elastic scattering `M1^2 = 2, M2^2 = 4`):**
   For `B2 = (0, 2, 1)` (first kind), `h(x_1) = 0, 1` give `1` trivial channel only; threshold opens at `h(x_1) = 2` (`B2'` flips to second kind).

8. **P8 (Inelastic thresholds for `M1^2 = M2^2 = 2`):**
   `B1 + B2 -> B1' + B2'` (`L_1' = L_2' = 1`): `(2, 4)` excitation opens at `h = 3` (`v^2 = 21/25`), `(4, 4)/(2, 6)` at `h = 4` (`2r` orbit only). `B1 + B2 -> B3 + gamma` (`L_3 = 2, m_g >= 1`): `M_3^2 = 2` only at `h = 0`, while `M_3^2 = 4, 6, 8` open at `h = 1`.

---

## Results (verified in `sims/run1509/results.json`)

1. **Observer-centered mirror and step (`P1, P2` held):**
   - `s_{p(x_0)} = T_{x_0} * s_10 * T_{-x_0}` holds identically as a 10x10 matrix for all 5 tested observers (`zero`, `a_e`, `a_u`, `x_{h=2}`, `T_bip`), keeps `x_rel` invariant, and swaps `L <-> f_rel`.
   - `D10(x_0) = s_{p(x_0)} * T9^30` equals `T_{x_0} * D10 * T_{-x_0}` identically for all 5 observers: exact `charpoly` is `(t - 1)^7 (t + 1) (t^2 - 17 t + 1)`, stretch `16.940971508067065`.
   - `G_10(x_0) = s_{p(x_0)} * G_9` is an involution ONLY at `x_0 = 0` (`False` at `a_e`, `a_u`, `x_{h=2}`, `T_bip`).
   - `T10_left(x_0)` and `T10_right(x_0)` always share the exact same degree-10 `charpoly` (reciprocal spectrum under inversion):
     - `x_0 = 0` and `x_0 = T_bip`: Lehmer's `t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1`, `lambda ~ 1.1762808182599176`.
     - `x_0 = a_e`: `t^10 - t^9 - 4 t^8 - 3 t^7 + 3 t^6 + 7 t^5 + 3 t^4 - 3 t^3 - 4 t^2 - t + 1`, `lambda ~ 2.632355705077012`.
     - `x_0 = a_u` AND `x_0 = x_{h=2}`: `t^10 - 2 t^9 - 3 t^8 + t^7 + 2 t^6 + t^5 + 2 t^4 + t^3 - 3 t^2 - 2 t + 1`, `lambda ~ 2.8220897044590827`.
     - Across ALL 240 roots `r`, `T10_left(r)` takes **59 distinct irreducible degree-10 polynomials** (all `mult(+1) = mult(-1) = 0`, zero `Phi_3..Phi_12` factors), with **Lehmer's `1.176280818` as the strict minimum** (attained by **12** roots, one for each nonzero `pair8(r, T_bip) in {-6..-1, 1..6}`) up to `5.645532095` (attained by 2 roots).

2. **Compton scattering (`P3, P4, P5` held):**
   - `B = (0, 1, 1)` + `(a, 0, m)`: 5 shells `(1, 56, 126, 56, 1)`, `Delta f = h(a - a') = 2(1 - cos(theta_8)) in {0..4}`, recoil `gamma_B' = 1 + h/2 in {1, 3/2, 2, 5/2, 3}`, `v'^2 = h(4 + h)/(2 + h)^2 in {0, 5/9, 3/4, 21/25, 8/9}`. Forward-time `m' >= 1` counts for `m = 1..6`: `1, 57, 183, 239, 240, 240`. At large `m`, both `1 - cos(theta_9)` and `Delta E / (E_gamma E_gamma')` scale as `O(h / m^2)` (shape, not a result).
   - `B = (r_e, 1, 2)` + `(a, 0, m)`: `h(x') = 1` (`Delta f = 0`, single root place) counts are `1` (`r_e`), `2` (`r_nu_c1`, giving `e -> e` or `e -> nu`), `14` (`r_nuc_c1`, `r_gluon`, `r_u`), `56` (+ `1` at `h = 0` for `r_Wplus`), `240` (`-r_e`).
   - `B = (0, 2, 1)` (first kind): `128` allowed (`1` at `h = 0` first kind, `126` at `h = 2` flipping to **second kind**, `1` at `h = 4` first kind; `112` odd-`h` forbidden).
   - `B = (x_{h=2}, 2, 2)` (second kind): **always `128` allowed** across all 5 test cases (because `x_{h=2} + a` is never in `2 E8`), with `2` staying in the same coset (`a' = +-a`), `124` or `126` moving to another coset, and `x' = 0` (first kind) occurring only when `a = -r_1` (`1` channel).

3. **Two-body scattering (`P6, P8` held; `P7` held for first-kind `B_2` with surprise for second-kind `B_2`):**
   - `M1^2 = M2^2 = 2` (`L1 = L2 = 1`): `h = 0` (`1/1/0`, `v^2 = 0`), `h = 1` (`2/1/0`, `v^2 = 5/9`), `h = 2` (`16/8/7`, `v^2 = 3/4`), `h = 3` (`56/28/27`, `v^2 = 21/25`), `h = 4` (`2*r`: `240/120/119`; non-`2E8`: `128/64/63`; both `v^2 = 8/9`).
   - `M1^2 = 2, M2^2 = 4` (first-kind `B2 = (0, 2, 1)`): `h1 = 0` (`1`, `v^2 = 1/9`), `h1 = 1` (`1`, `v^2 = 17/25`), `h1 = 2` (`65`: `64` second-kind + `1`, `v^2 = 41/49`), `h1 = 3` (`219`, `v^2 = 73/81`), `h1 = 4` (`577` on `2r`, `457` on non-`2E8`, `v^2 = 113/121`).
   - `M1^2 = 2, M2^2 = 4` (second-kind `B2 = (x_{h=2}, 2, 2)`): at `h1 = 1`, channel count depends on `pair8(x_1, x_{h=2})`: `+2` (`1`, `v^2 = 1/2`), `+1` (`9`, `v^2 = 17/25`), `0` (`27`, `v^2 = 7/9`), `-1` (`65`, `v^2 = 41/49`), `-2` (`126`, `v^2 = 7/8`).
   - Inelastic thresholds (`M1^2 = M2^2 = 2`): `(1, 1) -> (1, 1)` excitation `(2, 4)` opens at `h = 3` (`2` channels; `16` at `h = 4` non-`2E8`), `(4, 4)` at `h = 4` (`2*r`, `1` channel); `(1, 1) -> B3 + gamma` (`m_g >= 1`) gives `M3^2 = 2` (`240` channels) at `h = 0`, and opens `M3^2 = 4, 6, 8` at `h = 1` (`v^2 = 5/9`).

## Failed predictions, slips, and limits

- **Failed nuance on P7 (second-kind `B2`):** P7 predicted `h(x_1) = 1` would have only `1` trivial channel for `(M1^2, M2^2) = (2, 4)` (which held for first-kind `B2 = (0, 2, 1)` at `v^2 = 17/25`), and missed that for second-kind `B2 = (x_{h=2}, 2, 2)`, nontrivial elastic channels already open at `h_1 = 1` (even at the same `v^2 = 17/25`, giving `9` channels instead of `1`). Thus the `(2, 4)` elastic threshold depends on the body kind of `B_2`, not just `(M_1^2, M_2^2, v^2)`.
- **Slips caught during script execution:**
  1. Initial `run.py` printed `f"{fr(v2):5s}"`, failing with `ValueError` when `fr(0)` returned `int(0)`; fixed to `str(fr(v2))`.
  2. Initial `run.py` left `two_one_minus_cos8` as a `Fraction` instead of `fr(...)`, raising `TypeError` on `json.dump`; fixed to `fr(2 * (1 - F(pval, 2)))`.
- **Limits:**
  - Irreducibility of the 59 degree-10 polynomials for `T10_left(r)` was checked against `(t - 1)`, `(t + 1)`, and cyclotomic `Phi_3..Phi_12`, not full Galois factorization over `Z[t]`.
  - Two-body channels were restricted to positive levels (`L' >= 1`) and `h <= 4` (`shells[0..4]`). Standard-model names are PUT IN readings (`tower/charges.py`, `tower/standard_model.py`); no experimental measurements are compared.
