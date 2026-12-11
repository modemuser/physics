# B4 TheFiftyFive

Date: 4 Dec 2026. Frame: Reading A (the 55 matter roots meeting `{3, 4}` vs the triple `{0, 1, 2}`) AND Reading B (copy 4 vs copies 1–3).
Put-ins: Reading A dictionary (`CRY-1049`); Reading B old labels (`lib_hinge`); triple `{0, 1, 2}` selected by outward `W_7^4`; Frenkel-Kac cocycle for `a + b + c = 0` root triples.

## Searched first
Ran `.venv/bin/python scripts/registry.py find fifty five fixed pair mass` and `.venv/bin/python scripts/seen.py fifty five fixed pair mass` (and `place ten five anomaly`):
- `CRY-1109`: the 55 matter roots with `S` meeting `{3, 4}` carry the full anomaly of the 100 matter roots (`SU3^3 = 5`, `SU3^2 Y = 5/3`, `SU2^2 Y = -5/2`, `Y^3 = -25/36`, `sum Y = 0`, doublets odd).
- `CRY-1111`: the 150 leftover roots (all 240 minus the triple's 45 and their 45 conjugates) form 22 multiplets under `SM × SU(3)_fam × SU(2)'` (18 conjugate pairs + 4 self-conjugate), all capable of pairing with their opposites.
- `CRY-1114`: switching on `{3, 4}` gives up-type mass to tens at `{3, 4}` and down/lepton mass to the triple `{0, 1, 2}`.

## Predictions (written BEFORE running)
1. **(a) Decomposition of the 55**: Under SM (`SU(3)_c × SU(2)_L × U(1)_Y`), the 55 consist of `2` tens (`Q, u^c, e^c` at `3` and `4`, 20 roots) and `7` five-bars (`d^c, L` on `{3,4}` plus the 6 cross-pairs `{p, 3}, {p, 4}` for `p ∈ {0,1,2}`, 35 roots). Under `SU(3)_triple × SU(2)_pair × U(1)_triple`:
   - `20` tens at `{3,4}`: `(1, 2)` of `(SU(3)_triple, SU(2)_pair)` for each SM kind `(Q, u^c, e^c)`.
   - `5` five-bars on `{3,4}`: `(1, 1)`.
   - `30` cross five-bars on `{p, 3}` / `{p, 4}`: `(3, 2)`!
2. **(b) Mass/pairing triples `a + b + c = 0`**:
   - Between two roots of the 55 (no opposite): Higgs on `{3,4}` joins `ten_3` with `ten_4` (up-type `Q u^c Lbar`), and joins `ten_3` or `ten_4` with `5bar_{p, q}`? Wait: for `10_p 5bar_{q,r} H_{s,t}`, all 5 places are distinct! So `H_{3,4}` only pairs `10` and `5bar` inside `{0,1,2}`, NOT in the 55! To pair `10_3` with `5bar` in the 55, you need `H_{p, 4}` (cross-link, which mixes with `{0,1,2}`!) or `H_{p, q}` inside `{0,1,2}` (pairs `10_3` with `5bar_{r, 4}`!). Thus **no Higgs link inside `{3,4}` alone can give down/lepton mass to the 55 without touching the 45**; cross-links `{p, q} ⊂ {0,1,2}` give `10_{3,4} - 5bar_{r, 3/4}` mass WITHOUT touching `10_{0,1,2}`? Wait: `H_{0,1}` gives `10_2 - 5bar_{3,4}` AND `10_3 - 5bar_{2,4}` AND `10_4 - 5bar_{2,3}`! That touches `10_2` of the 45!
   - Pairing `a` in 55 with `b` in `-55` (opposites): `a + (-a) = 0` via Cartan/singlet steps! What about `a + b + c = 0` with `a ∈ 55`, `b ∈ -55` and `c` a step (`nu^c`, `X`, `gluon`, `W`)? A singlet step `c_{p,q}` (with `p, q ∈ {3,4}` or cross) can pair `55` with `-55` (vector-like mass) if a singlet VEV is allowed, or `SU(2)'` step `c_{3,4}` pairs `3 <-> 4`!
3. **(c) After fixed link `{3, 4}` is switched on**:
   - The massless remainder of all 100 matter roots (Wait: we must check both chiral 100 + 100 mirrors, and 100 alone!):
     - On `100` alone (`Q_L, u^c, d^c, L, e^c`): `{3, 4}` gives up-type mass to `Q, u^c` at `3, 4` (`12 + 6 = 18` roots, leaving `Q, u^c` at `{0,1,2}` massless) and gives down/lepton mass to `Q, d^c, e^c, L` on `{0,1,2}` (`Q_L(-1/3), d^c, e^c, L(-1)` on `{0,1,2}`, leaving `Q_L(+2/3), u^c, nu_L` on `{0,1,2}` and `d^c, L, e^c` on `{3,4}` massless)! Thus `{3, 4}` ALONE leaves an **incomplete** (and anomalous!) massless spectrum in the SM (up quarks on `{0,1,2}` massless, down/leptons on `{3,4}` + `7` five-bars massless)!
     - Wait: what if we restrict to the 55 + `-55` (110 roots) + `{3,4}`? Let's check exact anomaly sums of every massless remainder!
4. **(d) Reading B (copy 4 against copies 1–3)**:
   - Copy 4 (`16` roots) is anomaly-free by itself! Removing copy 4 leaves `3 x 16` (48 roots), which is ALSO anomaly-free, and copy 4 + `-copy 4` is vector-like (pairs with itself via Cartan or Higgs on `{tau_4, ...}`). Let's enumerate all `a + b + c = 0` triples on copy 4 and its opposite!
