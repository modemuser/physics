# B3 TheExchangeSign

Date: 4 Dec 2026. Frame: Reading A (the tick's frame, `E8 -> SU(5)_still x SU(5)_turn` with `248 = (24,1)+(1,24)+(10,5)+(10bar,5bar)+(5bar,10)+(5,10bar)` (from memory)).
Put-ins: Reading A dictionary (`CRY-1049`); 248-state Chevalley / Frenkel-Kac Lie algebra `e8` (`lib_hinge.ad_root_sparse` + simple coroots, Killing form `Tr(ad x ad y)`); neutral Higgs roots `Lbar^0` on `{p, q}`.

## Searched first
Ran `.venv/bin/python scripts/registry.py find antisymmetric exchange sign Yukawa bracket` and `.venv/bin/python scripts/seen.py antisymmetric exchange sign Yukawa bracket`:
- `CRY-1114` (`run 1871`): reported `M_pq M_qr M_rp / (M_pr M_rq M_qp) = -1` on all `10` triples of places (one colour block of `Q(2/3)` against `u^c`), concluding the up-type matrix is antisymmetric in places so one up-type generation is always massless. `CRY-1114`'s `open` note flagged: "The antisymmetry needs a second read: a mass term of two tens with a Higgs is symmetric in the standard construction once the fermions' exchange sign is counted; here only the bracket was used".
- `CRY-403` / `LIVE-STATUS`: noted `16 x 16 -> 10_S` + antisymmetric `E8` bracket forces `Y_4 = -Y_4^T` in another decomposition (`D_5 x A_3`), and `CRY-647` noted an antisymmetric link index vs symmetric copy index.

## Predictions (written BEFORE running)
1. **(a) Full 248-state trilinear invariant `T(a, b, h) = Killing([e_a, e_b], e_h)`**:
   - Because `Killing` is symmetric (`K(x, y) = K(y, x)`) and invariant (`K([x, y], z) = K(x, [y, z])`), the trilinear form `T(x, y, z) = K([x, y], z)` on ANY Lie algebra is **totally antisymmetric** in `(x, y, z)`, so `T(a, b, h) = -T(b, a, h)` when `a` and `b` are exchanged as full 248-state basis elements!
   - Now restrict to `(a = ten at p with SU(5)_still label I = (col, wk, Y), b = ten at q with SU(5)_still label J, h = Higgs on {p, q})`:
     Notice that inside `SU(5)_still`, `10_I x 10_J -> 5bar` (to pair with `5_H` -> `Lbar`? Wait: let's check the `SU(5)_still` indices of `(Q, u^c, e^c)`!):
     The invariant contraction `epsilon^{alpha beta gamma delta epsilon} 10_{alpha beta} 10_{gamma delta} 5_{epsilon}` (from memory!) is **SYMMETRIC** under swapping the two `10` representations `(alpha beta) <-> (gamma delta)` (because exchanging two pairs of indices `{alpha, beta} <-> {gamma, delta}` is an EVEN permutation of 4 indices, sign `(+1)`!).
     WAIT A SECOND! Let's check BOTH possibilities carefully!
     - `T(a, b, h)` on E8 is totally antisymmetric: `T(10_{I, p}, 10_{J, q}, H_{pq}) = -T(10_{J, q}, 10_{I, p}, H_{pq})`.
     - If the `SU(5)_still` gauge contraction `C_{I J}` (e.g. `Q_r(2/3) u^c_r` vs `u^c_r Q_r(2/3)`, or `Q_1(-1/3) Q_2(2/3) - Q_2(-1/3) Q_1(2/3)`, etc.) is **symmetric** (`C_{I J} = +C_{J I}`), then factoring out `C_{I J}` leaves the generation factor `M_{p q}` **ANTISYMMETRIC** (`M_{p q} = -M_{q p}`)!
     - Wait: what about **diagonal** elements `Q_I(p)` with `u^c_I(q)`? Wait: `Q_I(2/3)` is in `10_{i 4}` (`i=1,2,3`), `u^c_I` is in `10_{j k}` (`eps_{ijk}`), `e^c` is `10_{4 5}`! Look at `epsilon^{alpha beta gamma delta 5}` (where `H` is `5_H` with index `5`!):
       `10_{i 4} * 10_{j k} * 5_H^5` uses `epsilon^{i 4 j k 5}`!
       If you swap `p <-> q` for fixed `(I, J) = (Q_r(2/3), u^c_r)`: that is swapping `Q_r` at `p` with `u^c_r` at `q` vs `Q_r` at `q` with `u^c_r` at `p` (`10_{I,p} 10_{J,q}` vs `10_{J,p} 10_{I,q}`)!
       Wait: `T(10_{I, p}, 10_{J, q}, H_{pq}) = -T(10_{J, q}, 10_{I, p}, H_{pq})` is AUTOMATIC for ANY antisymmetric Lie bracket, whereas the Yukawa matrix `M_{pq}` for `(row = Q at p, col = u^c at q)` compares `T(Q_p, u^c_q, H_{pq})` against `T(Q_q, u^c_p, H_{pq})` (NOT `T(u^c_q, Q_p, H_{pq})`!!)!
       WHOA! Look at that distinction:
       Exchanging `p <-> q` in `(Q_p, u^c_q)` vs `(Q_q, u^c_p)` exchanges ONLY the generation places `p <-> q` while keeping `(I, J) = (Q, u^c)` in the SAME order!
       - Under `SU(5)_still x SU(5)_turn`, `248` has `(10, 5)` (`Q, u^c, e^c` on single places) and `(5bar, 10bar)` (`d^c, L` on pairs; `Lbar` is `(5, 10)`!). Wait: `H` (`Lbar^0`) has `SU(5)_still` index `5` and `SU(5)_turn` antisymmetric pair index `[p, q]` (`10` of `SU(5)_turn`)!
       - So the `SU(5)_turn` invariant contraction `(5_p) (5_q) (10bar_{[p,q]})` (Wait: `5 x 5 -> 10_A`!) is **ANTISYMMETRIC** in `p <-> q`!
       - Therefore `M_{pq}` MUST be antisymmetric in `(p, q)` **NOT as a cocycle artifact, and NOT merely because `[e_a, e_b]` is antisymmetric** — it is antisymmetric because in `E8`, the Higgs `Lbar` sits in the **antisymmetric two-index `10`** of `SU(5)_turn`, NOT in a single `5_H` singlet of `SU(5)_turn`!
       - Let's predict:
         1. In the full 248-state Killing form `K([e_a, e_b], e_h)`: the `SU(5)_still` part is **symmetric** (`C(Q_I, u^c_J) = +C(u^c_J, Q_I)` up to the Lie bracket's `(a,b)` swap, i.e., `T(Q_p, u^c_q, h_{pq}) = -T(Q_q, u^c_p, h_{pq})`!).
         2. Across ALL `3` colours (`Q_1 u^c_1`, `Q_2 u^c_2`, `Q_3 u^c_3`) and across `(Q(-1/3), u^c)` or `(Q, e^c)` if any, the cycle invariant `M_{pq} M_{qr} M_{rp} / (M_{pr} M_{rq} M_{qp}) = -1` holds universally!
         3. For fermions in a 4D Lagrangian, the Grassmann anticommutation `{psi_1, psi_2}` cancels the `psi_1 <-> psi_2` Lie-bracket antisymmetry ONLY when you swap BOTH the gauge/kind label `(I <-> J)` AND the generation index `(p <-> q)`! Fixing `(I = Q, J = u^c)` and swapping `p <-> q` STILL gives `M^T = -M` because the Higgs `H_{[p,q]}` itself is antisymmetric under `p <-> q` (`10` of `SU(5)_turn`, i.e., `epsilon_{pq...}` / `[p,q]` pair)!
         4. Therefore: **whether "one up-type generation always massless" stands**: YES for any neutral Higgs field `H_{[p,q]}` in `E8`'s `(5, 10)` representation (whose Yukawa matrix `M_{pq}` in `5 x 5` generation space is necessarily antisymmetric of rank `<= 4`!), AND on the `3`-place triple `{0,1,2}` any `3 x 3` antisymmetric matrix has rank `<= 2`, so **one up-type generation of the three is ALWAYS massless** at tree level from E8's `(5, 10)` Higgs! (To make all three massive requires breaking out of `E8`'s single `(5, 10)` Higgs, e.g. via higher-order / non-renormalizable terms, or `5_H` symmetric couplings not in E8's 248.)
       Let's test EVERY single piece of this prediction in `B3/run.py` on the exact 248-state E8 Lie algebra!
