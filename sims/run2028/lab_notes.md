# Run 2028 Lab Notes — Pentagon Mode & Tick-Window Averaged Mass Probe

## Searched First
- `.venv/bin/python scripts/registry.py find readings window Gram pentagon` & `seen.py` -> `HL-92` (`CRY-1198`, `CRY-1201`), `CRY-1632`.
- `.venv/bin/python scripts/registry.py find tick-window averaged mass` & `seen.py` -> `CRY-1778`, `CRY-1779`, `CRY-1780`, `CRY-1781`, `CRY-1782`.

## Tested (`sims/run2028/run.py`, 204 lines, 6.16s, float64 numpy)
- **Part A:** Linear $\overline{M}_k = \frac{1}{k}\sum_{t<k} M(t)$ vs Hermitian $\overline{G}_k = \frac{1}{k}\sum_{t<k} M(t)M(t)^\dagger$ over $k \in \{1,2,3,4,5,6,8,10,12,15,20,30\}$ under $W^t$ and $c_8^t$, on `tick_frame_label` Plain `5-2` (10 pairs `P`, bare `3x3` & `5x5->3x3` `up` slice without seesaw, `strict`/`wide`, `c0`/`trace`) and `old_label` (`3x3` Copies `1..3`), for `{I, K8inv, Q18_skew, 13_J13, Bm_min_I, Bm_min_real}`.
- **Part B:** Pentagon sub-modes `swap2` (`E6`, $S_{e6}$), `tri3` (`E7`, $P_3$), `sq4` (`C_4`), `pent5` (`W^6`), equal/order/1D mode-weight scans, and Mercator (`1, N, psi2, sech2` from $u_{\text{orb}}(L^0[P])$) 10-pair averages.
- Note: per our mid-run directive, 70-dps `mpmath` and `bipartite_g8_tits` verification were omitted.

## Failed Predictions First
- **P1a (linear collapse at $k=30$ under $W^t$):** FAILED — `lin_k30_collapse = 0/120` in `tick` `3x3` `strict` (`W^t` rotates places/colours/weak without zeroing $\overline{M}_{30}$), matching `herm_r3 = 120/120`.
- **P2 (breaking the `2.93x` / `0.0106`-vs-`2.70x` wall):** FAILED — zero-parameter and 1D mode-averaged $\overline{G}$ did NOT break `2.93x` (`ew9` best is `6.020x` PDG / `5.63x` `MZ_MEM` at `k=1` `Bm_min_real P=23 c0 5x5`), nor simultaneously achieve low `ew9` with `max|dV| <= 0.03`.
- **P4 (70-dps `std == bip_g8_tits`):** Not run (dropped per our directive).
- **HELD (P1b, P3):** `Bm_min_real` `3x3` `c0` hits `10/10` rank 3 per dynamics (`20/10` across `W, c8`), and `5x5->3x3` `up` slice reaches `ew9 = 6.020x` without explicit Schur seesaw; `tri3` / `c8` `k=3,8` / `exp` 1D mode mix shift `u/c` (`3.0..91.4`) and `max|dV|` (`0.0210..0.0405`) with `J_CKM != 0`.

## Results: STRUCTURE vs READING
- **STRUCTURE:** Exact pentagon sub-mode operators (`S_e6` order 2 swapping `2<->3`; `P3_tick` order 3 cycling `1->2->3`; `C4_tick` order 4 cycling `1->4->3->2`; `W^6` order 5 cycling `1->2->3->4->X`) all preserve `tick_frame_label` charges on 240 roots; Hermitian $\overline{G}_k$ keeps rank 3 across `120/120` `k=30` `W^t` cases and lifts `5x5->3x3` `up` without matrix inversion.
- **READING (PDG 2026 / `MZ_MEM` / CKM guides):**
  - Best `ew9` (Part A): `tick W k=1 Bm_min_real P=23 c0 strict up=5x5`: `ew9 = 6.020x` (`MZ=5.63x`), `u/c=64.05`, `t/c=172.8`, `dV=0.9977`, `J=0`.
  - Best `max|dV|` (Part A): `tick c8 k=8 Bm_min_I P=4X trace wide up=5x5`: `dV=0.0216` (`|V_us|=0.2069`, `J=-4.56e-5`), `ew9=132.52x`.
  - Best joint (Part A): `tick c8 k=3 Bm_min_I P=3X c0 strict up=5x5`: `ew9=34.72x`, `dV=0.0404` (`|V_us|=0.2354`, `J=-4.26e-7`), `u/c=91.43`, `t/c=3.4`.
  - Best `ew9` (Part B): `single_mode swap2 Bm_min_real P=23 c0 strict`: `ew9=6.567x`, `dV=0.9967`, `u/c=64.90`, `t/c=362.0`.
  - Best `max|dV|` (Part B): `mode_mix exp Bm_min_I P=14 c0 wide`: `dV=0.0210` (`|V_us|=0.2203`, `J=-1.09e-4`), `ew9=455.25x`.
  - Best joint (Part B): `single_mode tri3 Bm_min_I P=1X c0 strict`: `ew9=29.067x`, `dV=0.0405` (`|V_us|=0.2243`, `J=+2.04e-7`), `u/c=4.37`, `t/c=23.5`.
  - Best Mercator 10-pair (Part B): `merc_pent5 N Bm_min_real P=24 trace strict`: `ew9=40.88x`, `dV=0.9983`, `u/c=3.17`, `t/c=25.8`.

## Limits & Next Computation
- Float64 only (no 70-dps `mpmath` or `bip_g8_tits` check per directive); no free per-generation `10`-vs-`5bar` weights.
- Next: test `tick_frame_label` `Class C` (`1+2` mirror placements) combined with `Bm_min_I` and `5x5->3x3` seesaw or 2-parameter `(1D Higgs ratio, phase)`.
