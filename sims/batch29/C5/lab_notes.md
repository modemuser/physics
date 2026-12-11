# C5 Lab Notes

Script: `sims/batch29/C5/run.py` -> `sims/batch29/C5/out.txt` (exact integer/`Fraction` arithmetic on `src/python/physics/`).

Prediction check:
- Prediction 1 (three pairings `(12|34), (13|24), (14|23)` on 4 copies): **Held.** Under `OLD` (`via gN`), copies `1..4` of each matter kind share one common `f` (`e^c: -6`, `nu^c: 0`, `d^c: -2`, `e,nu: 3`, `u^c: 4`, `u,d: -1`), so all three pairings give identical pair link `m^2 = 2(f_a f_b + f_c f_d)` (`144, 0, 16, 36, 64, 4`) and identical `E_{12}` pair norm (`-132, 12, -4, -24, -52, 8`). Under raw `OL`, `f` steps by `-1` per copy, splitting the three pairings into three distinct integers (e.g., `e^c`: `52, 46, 44`; `E_{12}`: `-40, -34, -32`).
- Prediction 2 (`CRY-852/853` row of seven in `TL`): **Held sharply** (after fixing `tau` extraction to check all 3 sign choices per triangle, yielding all 8 vectors: 4 true `τ_1..τ_4` and 4 duals). In `TL` (`via gN^{-1}`), the 12 `OL` neutral `Higgs_10_6` roots `±(τ_j + τ_k)` are literally the 12 `TL` neutral doublet roots `L, Lbar` on the 6 pairs strictly inside `{1, 2, 3, 4}` (all with `f = ±3`), while the 4 `OL` copy doublets `(e, nu)` sit on `{('1','X')..('4','X')}`. Moreover, the true orthonormal basis vectors `τ_j` (`j=1..4`) satisfy `<τ_j, χ_k> = δ_{jk}` for `k ∈ {1..4}` and `<τ_j, χ_X> = +1/2`, `<τ_j, BVEC> = -3/2`.
