# Lab notes: B1 WhichTurnsBraidWithTheTick

## Searches before compute
1. `.venv/bin/python scripts/registry.py find "braid" "turn"`: found 909 records holding at least half (`MAT-110`, `MAT-111`, `CRY-294`, `CRY-1086`, `CRY-1102`, `CRY-1105`). Read `CRY-1102` (run 1860) and `CRY-1105` (run 1861) in full:
   - `CRY-1102`: `W^k, H^k` braid (`aba = bab`) for `k = 15, 10, 6` (`p = 2, 3, 5`), generating `S_3` (`6`), `SL(2,3)` (`24`), `SL(2,5) x C_5` (`600`). Sampled 60,000 conjugates `X` of `W`: `7` braided at all three primes (`5` in `(6, 24, 600)`, `2` in `(6, 12, 60)`), giving a rough estimate around a thousand among `11,612,160`.
   - `CRY-1105`: `Delta_5^3 W Delta_5^-3 = H`, no involution in `W(E8)` exchanges `W` and `H`.
2. `.venv/bin/python scripts/seen.py "braid" "clock"` — surfaced `sims/run1860/lab_notes.md`, `sims/run1861/lab_notes.md`, `sims/run1862/lab_notes.md` confirming `C(W) = <W> x <-1>` (order `60`) and sampled ~0.1% at `p = 5`, plus `CRY-1102` noted as not yet hostile-read.

## Existing primary run (`sims/batch13/WhichTurnsBraidWithTheTick/run.py`, pre-run)
Exact enumeration across all `11,612,160 = |W(E8)| / 60` conjugates `X` of `W` (`120` root lines split into `12` `<W>`-orbits of sizes `[15, 10, 15, 30, 5, 15, 5, 6, 10, 5, 3, 1]`, each line stabiliser `W(E7)` of order `96,768` conjugates of `W`):
- Exact braiding counts: `p2 = 5,419,008`, `p3 = 1,824,768`, `p5 = 6,520`, `all_three = 996`.
- `C(W)`-orbits on the `996`: `34` orbits (`33` of size `30`, `1` of size `6`).
- Group-order triples `(order_2, order_3, order_5)`: `(6, 24, 60): 420`, `(6, 12, 60): 330`, `(6, 24, 600): 240`, `(6, 12, 5): 6`.
- Bug spotted by inspection of `run.py` lines 27 / 420–448 and lines 330–337:
  1. `run.py` checked `C8 @ b_X` only on `orb[0]` (the first representative of each `C(W)`-orbit), so `coweight_bX_in_6_24_600` printed `[]` even though `H` itself is in `orb[33]` and satisfies `C8 @ b_H = [0, 0, 0, -1, 0, 0, 0, 0]` (`-omega_4`).
  2. `run.py` reported `34` `N(<W>)`-orbits on `all_triple_dict` because line 333 kept only images remaining inside `all_triple_dict` (`N(<W>)` elements with `k` coprime to `30`, `k != 1 mod 5`, move `W^6` to `W^{6k}`, which does not stay in the `(W^{15}, W^{10}, W^6)` braiding set).
  3. Group identifications in `run.py` gave `(order, |Z|, |G'|)` only, without checking presentations by coset enumeration or explicit isomorphisms.

## Predictions before running `supplement.py`
- P1 (Presentations & isomorphisms): Across all `34` orbit reps:
  - `(6, 1, 6)` satisfies `a^2 = b^2 = 1, aba = bab` -> coset enum `6` (`S_3`).
  - `(24, 2, 8)` satisfies `a^3 = b^3 = 1, aba = bab` -> coset enum `24` (`SL(2,3)`), with central involution `(aba)^2` of order `2`.
  - `(12, 1, 4)` satisfies the extra quotient relation `(aba)^2 = 1` -> coset enum `12` (`A_4`).
  - `(600, 10, 120)` satisfies `a^5 = b^5 = 1, aba = bab` -> coset enum `600` (`SL(2,5) x C_5`), with central order-10 element `(ab)^3`.
  - `(60, 1, 60)` satisfies `(ab)^3 = 1` (killing `Z` of order `10`) -> coset enum `60` (`A_5`).
  - `(5, 5, 1)` satisfies `a = b` -> coset enum `5` (`C_5`).
- P2 (Coweights & what singles out `H` inside the `240` of `(6, 24, 600)`): Checking ALL `240` elements of `(6, 24, 600)` (not just `orb[0]`), only a small subset (predict `<= 16`, possibly `H` and a couple of hub-less partners or `N`-mates) will fix a fundamental coweight `±ω_k` (`C8 @ b_X = ±e_k`). Inside those fixing `±ω_4` (`k=4`, node 4 / hub left out), `<b_W, b_X> = ±15` will hold for all `240`, while `X` fixing `±ω_4` AND having `s_gamma` braid via `<gamma, ±alpha_2> = 1` will pin down a very small number (predict `1` or `2` elements, `H` itself!).
- P3 (`N(<W>)` vs `C(W)` orbits): Of the `8` powers `k in {1, 7, 11, 13, 17, 19, 23, 29}` in `N(<W>) / C(W)` (`480 / 60 = 8`), only `k = 1` (`C(W)`) preserves `(W^{15}, W^{10}, W^6)` simultaneously (actually wait: `W^{10}` is preserved mod 3 when `k ≡ 1 (3)`, i.e. `{1, 7, 13, 19}`, and `W^6` mod 5 when `k ≡ 1 (5)`, i.e. `{1, 11}` -> intersection `{1}` only! So NO element of `N(<W>) \ C(W)` preserves all three clocks with fixed exponent `(15, 10, 6)` unless an accidental `W^k`-conjugate lands in another `W`-coset). Thus restricting `N(<W>)`-conjugation to `all_triple_dict` collapses back to the `34` `C(W)`-orbits, whereas under full `N(<W>)` in `W(E8)` several `C(W)`-orbits fuse or map outside `all_triple_dict`.
## Outcome vs predictions (`supplement.py`)
- P1 HELD: All `6` quotient presentations verified by `FpGroup` coset enumeration (`6, 24, 12, 600, 60, 5`), and every one of the `34` `C(W)`-orbit representatives checks its exact extra quotient relations (`(aba)^2 = 1` for `A_4`, `(ab)^3 = 1` for `A_5`, `a = b` for `C_5`, central `C_2` and `C_10` for `SL(2,3)` and `SL(2,5) x C_5` with `z_cent5 not in D_H5`).
- P2 FAILED ON THE UPSIDE (stronger result): Predicted `<= 16` elements in `(6, 24, 600)` fixing a fundamental coweight `±ω_k`; actual count across ALL `996` triple-braiders is **1** (`H` itself, fixing `±ω_4`, `C8 @ b_H = ±e_3`, `orb=33`, `|<b_W, b_H>| = 15`, `<gamma, -alpha_2> = +1`). No other triple-braider fixes ANY fundamental coweight `±ω_k`! (This also repaired the `orb[0]`-only bug in `run.py` line 420 which had missed `H` and printed `[]`.)
- P3 HELD (and explained `run.py`'s `34` `N(<W>)`-orbit bug): `N(<W>)` (`order 480`) keeps `{1: 996}` inside the `(W^15, W^10, W^6)` triple-braider set and sends `0` elements back into the `996` for `k in {7, 11, 13, 17, 19, 23, 29}`, mapping the `996` into a `7968 = 8 x 996` union of conjugates braiding with `W^k`.
- P4 HELD: `(-1) W (-1) = W` (not in `996`); `H^-1` braids at `p=2` (`True`), fails at `p=3` (`False`) and `p=5` (`False`).

