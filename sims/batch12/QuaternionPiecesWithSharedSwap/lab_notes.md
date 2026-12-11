# Lab Notes: B2 QuaternionPiecesWithSharedSwap

## Searched first
- `.venv/bin/python scripts/registry.py find quaternion pieces swap` (31 records: `BOT-393`, `CRY-609`, `CRY-1023`, `CRY-1036`, `CRY-1068`)
- `.venv/bin/python scripts/seen.py quaternion pieces swap` (`CRY-1023`, `CRY-1068`, `MAP-old.md`, `sims/run1714`)
- `.venv/bin/python scripts/registry.py find "V_112" invariant subspace`
- `.venv/bin/python scripts/seen.py "112" quaternion coin reversal`
- Reused: `sims/batch11/CoinAndSwapOnAQuaternionPiece/` (`run.py`, `CRY-1068`) and `sims/run1841/head.py`.
- Found: On a single `8`-dim piece `U(p, Lambda) = H x Lambda` (`p` one of `63` `E7` roots, `D_p = H x R^{12}`), the connected `e8` stabiliser's associative algebra leaves residuals `0.5000` for `S_8`, `1.0000` for `Rev` (`1.5e-15` in the disconnected part of `S(O(2) x O(10))`), `sqrt(3)/2` for `S_8 Rev`, and `0.5000` for `T_1`.

## Tested
- Relax the restriction `U = H x Lambda` inside `im(D_p)` (dim `48`) to:
  1. Direct sums `U = U_1 + U_2` over orthogonal root pairs `(p, q)` (`<p, q> = 0` in `E7`, where `D_p`, `D_q`, or `(D_p + D_q)` split cleanly inside `V_112`), orthogonal triples `(p, q, r)`, and four-copy pieces (`4 * 4 = 16`, etc.);
  2. Exact test of whether there exists a proper nonzero subspace `W < V_112` invariant under BOTH `S_8`-like coin + `Rev`-like reversal extensions OR invariant under the `e8` stabiliser + shared coin/reversal action, AND computing the smallest joint invariant subspace inside `V_112` containing a given piece `U(p, Lambda)` under the image of `e8` (keeping `U` or acting on `V_112`) together with candidate `S_8` and `Rev` extensions built from the orthogonal complement / `e8` centralisers.
- Report across both Frame A (`lib_batch9.RA`) and Frame B (`lib_batch9.RB`): which pieces join, dimension of smallest joint invariant subspace, and whether it is a quaternion subalgebra.

## Predictions (written BEFORE running)
- The smallest joint invariant subspace containing a piece under `e8` and shared swap/coin actions is all of `V_112` (`dim = 112`, no proper joint invariant subspace smaller than `V_112`), so the obstruction of `CRY-1023` / `CRY-1068` stands even in the relaxed multi-piece form.

## Results
- Verified `dim(e7 closure of U_0) = 112` (all of `V_112`): `V_112` is irreducible under `e7` (`commutant_dim = 4`, spanning `{1, I, J, K}`).
- **Orthogonal pairs (`945 / 1,953` pairs in `E7`; all `30` orthogonal partners of `p_0`) and triples:**
  - Every orthogonal partner of `p_0` has `dim(D_{p0} + D_{pj}) = 80` (`16`-dim intersection).
  - Across `15` disjoint orthogonal pair sums `U = U(p_0) + U(p_j)` (`dim = 16`): `keep_dim ∈ {17, 18, 30}`, `img_dim ∈ {10, 11, 19}`, `alg_dim ∈ {48, 64, 128}`, and **all `15` fail `S_8, Rev, S_8 Rev, T_1`** with exact residuals `res = (S_8: 0.5000, Rev: 1.0000, S_8 Rev: 0.8660, T_1: 0.5000)`.
  - Orthogonal triple `p = (1, 14, 33)` (`dim = 24`): `keep_dim = 10`, `img_dim = 10`, `alg_dim = 48`, `res = (S_8: 0.5774, Rev: 1.0000, S_8 Rev: 0.9129, T_1: 0.7071)`.
- **Inside a single `D_{p0}` (`H x R^{12}`):**
  - `k = 2` planes (`dim 16`, `H x R^4`): `keep_dim = 40`, `img_dim = 12` (`su(2)_p + su(2)_gamma + so(4)_{R4}`), whose associative algebra reaches `alg_dim = 256 = M_{16}(R)`, giving algebraic residuals `~1e-16` ONLY because `so(4)` makes the full matrix algebra `M_4(R) x M_4(R) = M_{16}(R)`; `S_8 (+) S_8` still lies outside the Lie algebra `g_keep|_U` (`12`-dim antisymmetric) and its Lie group `SO(4)_H x SO(4)_{R4}` (which never mixes `H` and `R^4`).
  - `k = 3` (`dim 24`) and full `D_{p0}` (`dim 48`): `res_S8 = 0.5105, 0.6124`, `res_T1 = 0.6533, 0.7500` (`Rev` `~0` via `so(12)` disconnected component / algebra).
- **Reading B copies & Reading A particle kinds:**
  - Reading B copies `1..4` (`8` odd planes, `dim 16` each): close under `su(2)_gamma` to `32`, under `e7` to **`112`**, with `e8_even` stabiliser `36`.
  - Reading A kinds `Lbar (14->24->112), L (26->36->112), Qbar (30->44->112), Q (30->44->112), X (12->12->112)` all close under `e7` to **`112`**.
- Prediction status: Confirmed — no orthogonal pair, triple, multi-copy, or multi-kind subspace carries a proper joint invariant subalgebra under `S_8` and `Rev` + `e8`; the smallest `e7`-invariant subspace is all of `V_112` (`112`).

## Slips / Limits
- Fixed two bugs during script run: incremental Gram-Schmidt for fast `alg_B`, and iterating `LH.COPIES.items()`.
- Note `alg_B` was capped at `256` on `dim >= 16`; exact group membership in `SO(4)_H x SO(4)_{R4}` distinguishes the `dim 16` associative-algebra saturation from genuine `e8`-group invariance.