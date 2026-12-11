# B2 TheExchangeSignDecided: pre-registered lab notes

## Searched first
- `scripts/registry.py find "antisymmetric" "exchange"`: `CRY-1114` (antisymmetric up matrix on 5 places), `CRY-1156` (Batch 14 B3 caveat on Weyl exchange sign).
- `scripts/registry.py find "weyl" "fermion"` / `scripts/seen.py "fifty five" "safe singlet"`: `MAT-119`, `CRY-300`, `CRY-109`, `CRY-154`.
- Read: `sims/batch14/TheExchangeSign/run.py`, `notes/batch14-draft-notes.md` (§1 B3), `notes/batch15/QUEUE.md`.

## Tested
Evaluate the full 248-state E8 Lie bracket trilinear `T(a, b, h) = Killing([e_a, e_b], e_h)` in two explicit field-theoretic settings:
1. **Setting (a): ONE left-handed Weyl multiplet `psi` in the adjoint `248`**, with Lorentz-invariant bilinear `psi_a psi_b := eps^{alpha beta} psi_{a,alpha} psi_{b,beta}` (which is **symmetric** under `a <-> b` for anticommuting Grassmann fields). Compute the full symmetrised vertex coefficient `S(a, b, h) = T(a, b, h) + T(b, a, h)` across all `248 x 248 x 248`, and specifically for `(Q_p, u^c_q, Lbar^0_{pq})`, `(Q_p, d^c_{qr}, L^0_{st})`, and `(e^c_p, L_{qr}, L^0_{st})` including all colour, weak, and place indices.
2. **Setting (b): The walk (two hands `psi_L`, `psi_R` as separate fields)**, where the mass swap joins `psi_{L,a}` to `psi_{R,b}` without exchange symmetry between `L` and `R`: the up-type mass matrix is `M^{(c)}_{pq} = T(Q_{c,p}, u^c_{c,q}, h_{pq})` directly, evaluated on the triple `{0,1,2}` and on all `5` places.

## Predictions (written BEFORE running)
1. **Setting (a):** Because `T(a, b, h) = K([e_a, e_b], e_h)` is strictly antisymmetric in `(a, b)` for ALL `a, b in 248`, `S(a, b, h) = T(a, b, h) + T(b, a, h) = 0` identically (rank `0`) for `(Q, u^c, Lbar)` — AND ALSO for `(Q, d^c, L)` and `(e^c, L, L)`! Thus for ONE Weyl multiplet in the `248` coupled directly by the E8 bracket, **all up-type (and down/lepton) masses vanish identically at this level** (`0` non-zero singular values, NOT "one up-type generation massless").
2. **Setting (b):** With two hands as separate fields (`psi_L` and `psi_R`), `M^{(c)}_{pq}` is NOT symmetrised between `Q` and `u^c`; its `3x3` block on `{0,1,2}` (for equal Higgs VEVs) is antisymmetric with singular values `(sqrt(3), sqrt(3), 0)` per colour (`5x5` rank 4 with 1 zero per colour), so **"one up-type generation massless"** holds in Setting (b).
3. Note that down-type and lepton mass matrices in Setting (b) (`Q_p d^c_{qr}` and `e^c_p L_{qr}`) join different SU(5)_still representations (`10` and `5bar`), so on `{3,4}` they give rank 3 (`I_3`) on the triple `{0,1,2}` with no forced zero.
