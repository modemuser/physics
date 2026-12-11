# Lab notes — B13 `TheFourAndTheHand`

**Date:** 2026-12-04  
**Question:** `E_7`'s clock of four `W_7^3` (whose centre `z` in the order-96 group `<W_7^3, H_7^3>` is a complex structure on a 4-space, `CRY-1108`). On the `81` roots of the three generations and on the `12`-rings under `W_7`:
1. Does `W_7^3` (or `W_7^6`) exchange the two hands in any sense — specifically, does it map left-handed doublets to right-handed singlets (`Q -> u^c, d^c`; `L -> e^c`)?
2. Is the clock of four of the families' storey the hand (`four = two hands × two members`)?
3. Tabulate the particle kind (`Q`, `u^c`, `d^c`, `L`, `e^c`, charges/doublet-singlet) along each `W_7^3` `4`-ring (and `12`-ring) in **both** Reading A (tick's frame) and Reading B (old labels, `H_7^3`).

**Searches run first:**
1. `scripts/registry.py find W7^3 clock four hand 96 81` -> `CRY-1108` / `CRY-1111` (3 gens = 81 roots under `W_7`).
2. `scripts/seen.py W7^3 96 81 hand clock four` -> `CRY-1111`, `CRY-670`.

**Pre-registered predictions (before running):**
1. From `B4`: `W_7^4` (order 3) fixes labels (`kind`, `T_3`, `colour`) along a `12`-ring (`3` generations), while `W_7^3` (order 4) **mixes kinds** (`4` positions inside each `12`-ring)!
2. Under **Reading A** (`81` generation roots = `48` on `12`-rings + `30` on `6`-rings + `3` fixed/triple): `W_7^3` (which commutes with `W_7^4` so it acts inside each `(12)`-orbit's `4` `W_7^4`-orbits!) must cycle `4` distinct particle states/kinds — check whether those `4` slots pair `(2 left-handed doublets)` + `(2 right-handed singlets)` (e.g. `Q(u), Q(d), u^c, d^c` or `L(nu), L(e), e^c, ...`) OR keep chirality fixed inside `10`/`5bar` (`Q <-> u^c <-> e^c` inside `10`, vs `d^c <-> L` inside `5bar`, wait: `10` has `Q(6) + u^c(3) + e^c(1)`! Only `45` matter roots sit on `{0,1,2}`? NO! `B4` showed the `81` roots of `<W_7, W^5>` ARE NOT `{0,1,2}`'s `45`!).
3. Under **Reading B** (old labels, where every `16` is chirality-split into left-handed doublets `Q, L` vs right-handed singlets `u^c, d^c, e^c, nu^c`, and `H_7^3` is the conjugate order-4 clock): `W_7` has `(12, 6, 4)` orbits on `240` roots (`W_7` is constructed inside `E_7` which commutes with `SU(2)_L`? No, `TH7 = alpha_max(E7)` commutes with `E_8`'s `alpha_8` / copy sector — wait!). Let's check exact orbit tables of `W_7^3` on the `81` generation roots (`A`), on ALL `12`-rings (`A` & `B`), and on `H_7^3` (`B`), WITHOUT assuming whether `Q <-> u^c, d^c` occurs or whether `W_7^3` stays within `Q / u^c` or swaps hands!
