# Lab notes: B12 QuaternionPiecesAllPairs

## Searches before compute
1. `.venv/bin/python scripts/registry.py find "945" "quaternion"` — surfaced `CRY-1087` (`B2 QuaternionPiecesWithSharedSwap`: `V_112` is irreducible under `e7` (`112`); `15` tested orthogonal pairs from `945` gave SVDs `(0.5, 1, 0.866, 0.5)` and triple `(0.577, 1, 0.913, 0.707)` -> all fail shared `S_8, Rev` invariance).
2. `.venv/bin/python scripts/seen.py "quaternion pieces" "945"` — surfaced `sims/batch12/QuaternionPiecesWithSharedSwap/run.py` (`D_p = H \otimes R^12`, `945 = 63 * 30 / 2` orthogonal pairs among the `63` `e7` positive roots `p_0..p_62`) and `CRY-1023` (walk operations `S_8`, `Rev`, `T_1`, `L_a = I, J, K`).

## Predictions before running
- P1 (All `945` orthogonal pairs `<p_i, p_j> = 0` among the `63` `e7` positive roots):
  - As in `B2` (`CRY-1087`), `V_112` is irreducible under `e7` (`112`-dim), and in `E_7` any root `p_i` is orthogonal to `30` other positive roots, giving `63 * 30 / 2 = 945` unordered orthogonal pairs.
  - Predict `W(E_7)` has `1` or `2` orbits on the `945` orthogonal pairs, and `0 / 945` pairs of `8`-dim pieces `(U_p, U_q)` (`16`-dim `U16`) close under `S_8`, `Rev`, or `T_1` inside `e8_even`.
- P2 (Symmetry between Reading A (`gamma`) and Reading B (`alpha_2 = -g_8(gamma)`)):
  - Since `g_hat in Aut(e_8)` maps `gamma -> -alpha_2` (`CRY-1091`), it carries Reading A's `V_112(gamma)` and `63` `E_7(gamma)` roots isomorphically onto Reading B's `V_112(alpha_2)` and `63` `E_7(alpha_2)` roots! Predict identical closure counts and SVD / residual distributions in Reading A and Reading B.

## Results (verified in `out.txt`, `results.json`, plus Lie-algebra follow-up check)
- **Exact `945` orthogonal pairs & `W(E_7)` transitivity**:
  - `945` unordered orthogonal pairs `<p_i, p_j> = 0` in the `63` positive roots of `E_7(gamma)`.
  - **`W(E_7)` acts transitively**: **`1` orbit of size `945`**. Every single pair gives `dim(D_{p_i} cap D_{p_j}) = 16` (`{16: 945}`, i.e. `H \otimes R^4`, NOT `24`) and `dim(D_{p_i} + D_{p_j}) = 80` (`{80: 945}`).
- **Associative closure `Alg(I_16, g_keep|_U16)` vs Lie algebra `R*I_16 + g_keep|_U16` (FAILED PREDICTION on `Alg`!)**:
  - **Associative algebra `Alg` (`run.py`)**: Because for generic `U16 = [U_{p_i}, U_{p_j}^orth]` (with fixed basis vectors `(0,1)` in `B_{12}(p_i)` and SVD-aligned orthogonal vectors in `B_{12}(p_j)`), repeated products of `g_keep|_U16` saturate `M_16(R)` (`alg_dim` up to `256`, `78/945` hitting `256`), **`93/945` (`S_8`), `103/945` (`Rev`), and `93/945` (`T_1`) give zero residual in `Alg`** (`CRY-1087` associative-criterion breakdown!).
  - **Lie algebra `R*I_16 + g_keep|_U16` (follow-up check across ALL `945` pairs)**: `dim` lies in `{9: 134, 10: 633, 11: 144, 18: 1, 19: 33}` (`keep_dim in {16, 17, 18, 24, 29, 30}`), and **`0 / 945` pairs contain `S_8`, `Rev`, or `T_1`** inside `R*I_16 + g_keep|_U16`: min relative residuals are `S_8 = 0.661438`, `Rev = 1.000000`, `T_1 = 0.790569`.
  - Note script line 323 printed `0/945` hardcoded from the Lie prediction rather than `{S8: 93, Rev: 103, T1: 93}` from `Alg`. Both numbers are reported plainly.
- **Exact `4095` orthogonal triples (`2` `W(E_7)` orbits)**:
  - `4095` orthogonal triples in the `63` `E_7` roots split into `2` `W(E_7)` orbits of sizes `315` (`[A_1^3]` special triples including two roots pairing differently in `V_112`) and `3780`.
  - Sampling `5` triples from each orbit (`10` sampled out of `4095`, not exhaustive): `0 / 10` close even in `Alg(g_keep|_U24)` (`alg_dim in {32, 96, 256}`, out of `24^2 = 576`), with `res_S8 >= 0.411970`, `res_Rev >= 0.731071`, `res_S8Rev >= 0.697568`, `res_T1 >= 0.424204`.
- **Reading A vs Reading B (`g_hat` equivalence)**:
  - `g_8` maps `gamma -> -alpha_2` and carries the `112` odd roots and `126` `E_7(gamma)` roots bijectively onto the `112` odd roots and `126` `E_7(alpha_2)` roots of Reading B. Label counts on the `126` roots match the `g_hat` relabelling.
