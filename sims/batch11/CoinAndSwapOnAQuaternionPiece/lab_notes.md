# B4 `CoinAndSwapOnAQuaternionPiece`: Coin and mass swap on a quaternion piece aligned with a root su(2) of E7

Date: 3 Dec 2026. Folder `sims/batch11/CoinAndSwapOnAQuaternionPiece/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact `Fraction` / integer matrices on the `112` odd states of `e8` (from `sims/run1841/head.py`) + exact SVD rank/least-squares tolerances (`< 1e-12`) + `sympy` exact checks for candidate residuals. No Lean, registry, git. Exploration: deciding calculation for `CRY-1023` item (4) (`run 1841`).

Reuses (imported, unedited): `sims/run1841/head.py` (`112` odd states, `Ck`, `I_, J_, K_`, `e7_p`, `lines`, `roots`, `R`, `CM`), `sims/run1841/run.py` (`su2_ops`, `tfk`, `R^12` bimodule setup), `sims/run1660/lib1659.py` (`L`, `R`, `S8` coin `2 u u^T - 1`, `Rev`, `T1` swap), `Physics/Particles/HubLessConjugateToTick.lean` (`wordG`, Frame B <-> Frame A conjugation).

## Searched first
- `registry.py find "CRY-1023"`: run 1841 shows `R^8 = H^2` has commutant dims `16` (`{L}`), `8` (`{L, Rev}`), `5` (`{L, S8}`), `1` (`full step`); for the walk-turn-kept `m = +-1` piece in `V_odd`, `e8` keeps the piece via a `7`-dim algebra (`3` from `su(2)_gamma` + `4` from `E7`), leaving the symmetric coin `S8` (`det = -1`) and `Rev` at residual `1`. Item (4) left open: whether for any of the `63` root `su(2)` of `E7` (`D_p = H x R^12`, `28` quaternions -> `20`-parameter 2-planes `Lambda` in `R^12`) and an `8`-dim piece `U(p, Lambda) = H x Lambda`, the coin `S8` (or `S8 Rev`, `det = +1`) and the mass swap come from one `e8` algebra/group automorphism keeping the piece.
- `seen.py "63 root"`, `seen.py "CoinAndSwap"`: 0 hits.

## Tested (exact integer matrices on 112 odd states + exact Lie algebra / group checks)
For each of the `63` positive roots `p` of `E7` (`e7_p`, orthogonal to `gamma`):
1. Build `su(2)_p = [ad(e_p - f_p), ad(e_p + f_p)...]` on `V_odd` (`112 x 112`) and `su(2)_gamma = [I_, J_, K_]`.
   - Compute exact commutant dimension of `su(2)_p u su(2)_gamma` on all `112` states (`64` fixed + `48` `(2, 2)` bimodule `H x R^12`), and on the `48`-dim `D_p = H x R^12`.
2. Classify the `20`-parameter Grassmannian `Gr(2, 12)` of `2`-planes `Lambda` in `R^12` under:
   - the `E7`-centraliser of `su(2)_p` acting on `R^12` (`so(12) -> SO(12)`, 1 orbit continuously), and
   - discrete / root-aligned plane classes in `R^12` (roots / lines of the `12` quaternion planes inside `D_p` and their Frame A vs Frame B particle kinds!).
3. For every `p in e7_p` (all 63) and representative/exhaustive `2`-plane classes `Lambda subset R^12` (`8`-dim piece `U = H x Lambda`):
   - Compute the subalgebra `g_keep(p, Lambda) = { X in e8 : X(U) subset U }` (exact nullspace on `U^perp` from integer `Ck` matrices) AND the subset commuting with `{su(2)_p, su(2)_gamma}`.
   - Compare the Lie algebra `Alg(g_keep|_U)`, the connected group `exp(g_keep|_U)` (always `det = +1`), and Weyl/normaliser reflections keeping `U`, against the walk's operators on `R^8 = H x R^2`:
     * `S8 = 2 u u^T - 1` (`det = -1`),
     * `S8 @ Rev` (`det = +1`),
     * `T1` (`mass swap`, swapping `L_a <-> +-R_a`),
     under ANY `H`-bimodule identification `U -> R^8` (using the `13`-parameter `(Sp(2) x SO(3))` / orthogonal change-of-frame freedom and allowing all unit/plane identifications).
4. Table `63 x piece x residual (coin, coin*Rev, swap)` + Frame A vs Frame B particle-kind breakdown of the `48`-dim `(2, 2)` pieces.

## Predictions (written BEFORE running)
1. **Commutant on `112` odd states:** On `V_odd = (1, 2)^32 + (2, 2)^12 = R^64 + (H x R^12)`, `su(2)_gamma` acts on `(1,2)^32` as `H_right` and on `(2,2)^12` as `R_a`, while `su(2)_p` acts as `0` on `R^64` and as `L_a` on `H x R^12`. Thus the commutant of `su(2)_p u su(2)_gamma` inside `End(R^112)` is `M_32(H) + M_12(R)`, of real dimension `32^2 * 4 + 12^2 = 4096 + 144 = 4240` (and `144 = 12^2` on `D_p`).
2. **Centraliser and `2`-plane orbits:** In `e7` (`dim 133`), the centraliser of `su(2)_p` has dimension `66` (`so(12)`, acting on `D_p` as `I_4 x so(12)`). Continuously `SO(12)` acts transitively on ALL oriented `2`-planes `Lambda in Gr(2, 12)` (1 continuous orbit of dim `20`); discretely under root-planes, `D_p` splits into `12` quaternion planes (= `6` quaternion lines of `4` roots each? Check exact line structure per `p`: `12` planes in `R^12`!), classified by Frame A and Frame B kinds.
3. **Coin & swap residuals on `U = H x Lambda`:**
   - The Lie subalgebra `g_keep(p, Lambda) = { X in e8 : X(U) subset U }` acting on `U` is contained in `su(2)_p + su(2)_gamma + so(2)_Lambda` (dim `3 + 3 + 1 = 7` on `U`!), because `SO(12)` elements preserving `Lambda` can ONLY rotate inside `Lambda` (`SO(2)`, det `+1`!) and have NO reflection (`-1`) swapping the two orthogonal vectors of `Lambda`.
   - Even if one allows ALL of `g_keep(p, Lambda)` without requiring `[X, su2_p] = 0`: wait — could there be extra roots of `e8` outside `e7` or off-diagonal inside `e8` that keep `U`?! Wait: any `X in e8` commutes or doesn't commute with `I_, J_, K_`? Elements of `e8` outside `e7` lie in `56 x 2` (`(112)` odd space — Wait: we are acting ON `V_odd` with `V_even = E7 + su(2)_gamma`! Every `X in e8` that maps `V_odd -> V_odd` MUST lie in `e7 + su(2)_gamma` (`V_even`)!). And `[e7, su(2)_gamma] = 0`, `[su(2)_p, so(12)] = 0`! Wait: `so(12)` + `su(2)_p` + `su(2)_gamma` IS the whole stabiliser of `su(2)_p` in `e7 + su(2)_gamma`? Wait: what about roots in `e7` that DON'T commute with `su(2)_p` (`32 x 2 = 64` roots of `e7` outside `so(12) + su(2)_p`)? Those mix `(2,2)^12` with `(1,2)^32` (`D_p <-> fixed_64`), so they CANNOT map `U subset D_p` into `U` unless their projection happens to vanish on `Lambda`!
   - Therefore, on EVERY piece `U(p, Lambda)`, `g_keep(p, Lambda)` acts on `U = H x Lambda` at most as `so(4)_H + so(2)_Lambda` (`su(2)_p x su(2)_gamma x SO(2)_Lambda`):
     * Neither `S8` (`det = -1`, needs reflection on `Lambda` AND mixes `L_a` with scalar), nor `S8 @ Rev` (`Rev` flips the two copies / axes of `Lambda` with a quaternion/matrix twist), nor `T1` (`mass swap`, which conjugates `L_a <-> R_a` = outer automorphism `q -> bar(q)` inside `H`) lies in `exp(g_keep|_U)` or even in `Alg(g_keep|_U)` (check exact residuals!).Wait: can complex conjugation `q -> bar(q)` (the swap `L_a <-> R_a`) sit in `W(E8)` keeping `U` (`det = +1` on `H x R^2`)? Check whether ANY `e8` automorphism (`W(E8)` element normalizing `U`, or even `Alg(su2_p, su2_gamma, so2_Lambda)`) realises `S8`, `S8 @ Rev`, or `T1`! Expect **coin (`S8`) residual > 0** (excluded from any connected group by `det = -1`), and check exact residuals for **`S8 Rev`** (`det = +1`) and **`T1`** (`swap`) across all `63` `p`!

## Results
- **Exact commutant of `su(2)_p u su(2)_gamma` on `112` odd states (`results.json`, `out.txt`):**
  - Across all `63` positive roots `p` of `E7`, `V_odd = F_p (64) + D_p (48 = H x R^12)`.
  - Cross-block singular values `>= 1.000` force `M_cross = 0`; on `D_p` commutant is `M_12(R)` (`dim = 144`); on `F_p` commutant is `M_16(H)` (`dim = 1024`); total commutant on all `112` states has exact dimension **`1024 + 144 = 1168`** (verified for `p0` + `144` on `p0..p2`).
- **Centraliser in `E7` and `2`-plane classes in `Gr(2, 12)`:**
  - In `E7` (`133`), the centraliser of `su(2)_p` has exact dimension **`66`** (`so(12)`, acting faithfully as `I_4 x so(12)` on `D_p = H x R^12`), acting transitively (`1` continuous orbit) on oriented `2`-planes `Lambda in Gr(2, 12)` (`20` parameters). Testing `coord_01`, `coord_23`, and `3` random `2`-planes gives identical `keep_dim = 52`, `img_dim = 7`, and exact same residuals.
  - Across all `63` roots `p`: stabiliser in `even_136` has `keep_dim = 52` (`46` commuting with `{su(2)_p, su(2)_gamma}` = `so(2)_Lambda (1) + so(10)_{Lambda^perp} (45)`, plus `3 + 3` from `su(2)_p, su(2)_gamma`), acting on `U = H x Lambda` with Lie image dim **`7`** and associative algebra `Alg(g_keep|_U)` dim `32` (`M_4(C) = M_4(R) x span{I_2, eps_2}` for `41/63` roots; `33..44` when off-centraliser elements couple `H` and `Lambda`).
- **Residuals of coin (`S8`), reversal (`Rev`), `S8 * Rev`, and mass swap (`T1`) across all `63` `p`:**
  - **`det(S8) = -1`**, **`det(Rev) = +1`**, **`det(S8 * Rev) = -1`** (so **both `S8` and `S8 * Rev` are excluded from any connected Lie group `exp(e8)`**), and **`det(T1) = -1`**!
  - In `Alg(g_keep|_U)` across ALL `63` root `su(2)` of `E7` (`min` relative residual):
    * **`coin (S8)`: `0.500000`** (`0` pieces have residual `0`),
    * **`Rev`: `1.000000`** in `Alg(g_keep)`, though in the **disconnected component `S(O(2) x O(10)) subset SO(12) subset E7 subset E8`**, `G_rev = exp(pi X)` pairing a `Lambda`-reflection with a `Lambda^perp`-reflection keeps `U` (`1.491e-15`) and acts on `U` as `I_4 x diag(1, -1)` (conjugate by `45°` in `Lambda` to `Rev = [[0, I4], [I4, 0]]`, `det = +1`!),
    * **`S8 * Rev`: `0.866025` (`sqrt(3)/2`)**,
    * **`T1_swap`: `0.500000`** (moreover `0 / 63` roots `p` of `E7` are congruent to `gamma mod 2 Q(E8)`, so NO element of `W(E8)` preserving `V_odd` can conjugate `gamma <-> p` to realise `L_a <-> +-R_a` on `U`!).
- **Frame A vs Frame B particle kinds of the `63` roots `p` and their `D_p` pieces:**
  - Frame A `p`: `dbar: 17, d^c: 13, u^c: 11, nu^c/singlet: 10, ebar: 5, ubar(u): 4, gluon: 3`.
  - Frame B `p`: `other_triplet_or_10_6: 18, Higgs_10_6: 5, gluon: 3, leptoquark_3_2: 3, room_carrier: 2, matter(1..4): 32`. Every single `p` in both frames fails to carry coin + swap (`residual >= 0.5`).

## Slips & Limits
- Caught during run: `Rev` in `lib1659.py` is `[[0, I_4], [I_4, 0]]` while `G_rev` tested `exp(pi X_{1,2})` giving `diag(I_4, -I_4)` (`45°` rotated reflection in `Lambda`, `1.0` diff before `45°` basis rotation of `Lambda`); rotating `Lambda` by `45°` yields `Rev` directly from `SO(12) subset E7`.
- Notice also a surprise relative to `S8 * Rev`: `S8 * Rev` has `det = -1` (since `det(S8) = -1, det(Rev) = +1`), NOT `+1`, so even `S8 * Rev` cannot lie in any connected `exp(e8)` subgroup!
- Verdict for `run 1841` item (4): **No piece aligned with any of the `63` root `su(2)` of `E7` carries the coin and the mass swap as an `e8` automorphism (`>= 0.5` residual everywhere).**
