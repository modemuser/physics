# Run 1505 lab notes: Energy's two seats and label drift off the stack

Date: 28 Nov 2026
Owner: Explorer (Run 1505)
Task: Atlas sheet `notes/atlas-stack-web/energy-and-label-drift.md`, closing two loose ends on `notes/ATLAS-STACK-WEB.md`:
1. Label drift off the stack under a day (and across all 256 orientations of the 9 mirrors), plus co-moving / relative labels against an observer place `p(x_0)`.
2. Energy's two seats (`CRY-269`): joining stack frequency `omega = pair8(a, T)` and web frame energy `f = (x^2 + M^2) / (2 L)`.

---

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (provided by coordinator and verified against `notes/ATLAS-STACK-WEB.md` and `registry/results/crystal.jsonl`):
1. `"three directions space frame four nine eight"`: found CRY-128, CRY-190, CRY-246, CRY-266.
2. `"energy two seats label drift double cover Tits"`: found CRY-269 (energy has two seats that do not agree: frame `f` in the web's Galileo form vs frames a day `pair8(a, T)` on the stack), CRY-272 (labels read on `x` drift off the stack by `L * T` per day, so an electron reads a different charge a day later), CRY-259 (half-steps straight line), CRY-265 (what moves on the web).

Also read clean-crystal files `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/days.py`, `tower/stack.py`, `sims/run1390/run.py`, `notes/ATLAS-STACK-WEB.md`, `notes/atlas-stack-web/kept-and-persisting.md`, `notes/atlas-stack-web/what-moves.md`, and `notes/atlas-stack-web/the-tenth-mirror-and-the-observer.md`.

Gap confirmed: Nothing yet checks which combinations of Standard Model labels are immune to day drift, whether a co-moving label reading solves label drift for interacting web things (and what `T9` and `s_10` do to it), or how stack frequency `pair8(a, T)` couples to web frame energy `f` when a stack root meets a web body across `D` days.

---

## What is put in

- Clean crystal only: E8 diagram and node order (`tower/e8.py`), Standard Model charge readings (`tower/charges.py`, `tower/standard_model.py`: `colour c1, c2`, `weak T3`, `hyper_A Y`, `electric Q`), E9/E10 coordinates `(x, L, f)` with `square = pair8(x, x) - 2*L*f` and `M^2 = 2*L*f - pair8(x, x)` (`tower/stack.py`).
- The bipartite 9-node day shift (F first, CRY-259 / CRY-265): `T_bip = (1, 0, 0, 3, 0, 2, 0, 1)` (`pair8(T_bip, T_bip) = 30`), giving `T9^30(x, L, f) = (x + L*T, L, f + pair8(x, T) + 15*L)`.
- The out-from-hub orientation (CRY-248 / `sims/run1390/run.py`): `T_hub = (3, 6, 8, 15, 10, 6, 3, 1)` (`pair8(T_hub, T_hub) = 30`), and all 256 orientations of the 9-node tree `EDGES9`.
- Observer / background place `p(x_0) = (x_0, 1, h(x_0) - 1)` where `h(x_0) = pair8(x_0, x_0) / 2`.
- Pure Python exact arithmetic (`fractions.Fraction`, `int`).

---

## Numbered predictions (written BEFORE running `run.py`)

- **P1 (SM drift and day-invariant SM subspace on `T_bip` and `T_hub`)**:
  Under `x -> x + L*T`, a linear label `ell(x) = pair8(x, w)` is invariant at all levels `L` iff `pair8(T, w) = 0`.
  - On `T_bip = (1, 0, 0, 3, 0, 2, 0, 1)`, `(c1, c2, T3, Y, Q)` drift by `(+2, -4, -3/2, -5/2, -4) * L`, so none of the 5 SM labels alone is invariant, and `dim(T_bip^perp intersect V_SM) = 3` (spanned by e.g. `2*c1 + c2`, `5*T3 - 3*Y`, `Q - c2`).
  - On `T_hub = (3, 6, 8, 15, 10, 6, 3, 1)`, `(c1, c2, T3, Y, Q)` drift by `(-2, -2, -3/2, -5/2, -4) * L`, so none of the 5 SM labels alone is invariant, and `dim(T_hub^perp intersect V_SM) = 3` (spanned by e.g. `c1 - c2`, `5*T3 - 3*Y`, `Q - c1 - c2`).

- **P2 (All 256 orientations of the 9 mirrors)**:
  - Across all 256 cuts, `T` never lies wholly in the 4D room `V_SM^perp`, so `dim(T^perp intersect V_SM) = 3` in all 256 cuts.
  - Because the 256 day vectors form a Weyl orbit (of `fund(3)`), there exists at least one cut (and strictly fewer than 128 cuts) in which electric charge `Q` alone is invariant (`pair8(T, w_Q) = 0`), and likewise non-zero proper counts of cuts where `T3`, `Y`, `c1`, or `c2` alone is invariant.

- **P3 (Room labels and full 7D `T^perp`)**:
  The 4 room-ladder labels `(pair with node 6, node 7, node 8, closing node)` drift by `(+4, -3, +2, -1) * L` on `T_bip` and `(-1, -1, -1, -1) * L` on `T_hub`, leaving a 3-dimensional invariant subspace inside the 4D room for each cut, and `dim(T^perp) = 7` overall (3 SM + 3 room + 1 mixed combination linking SM and room).

- **P4 (Co-moving / relative labels off the stack)**:
  - Relative tilt `Delta_u = x1/L1 - x2/L2` and `L2*x1 - L1*x2` are exactly invariant under every stack shift `T_u` and every day `T9^30`.
  - Relative reading `x_rel(v; p) = x - L*x_0` (against `p(x_0) = (x_0, 1, h(x_0) - 1)`) keeps all 8 E8 labels (all 5 SM + all 4 room) invariant under all shifts `T_u` and days `T9^30`, and strictly additive in every meeting `v1 + v2 = v3`.
  - Inside a day, a single double half-step `T9` rotates `x_rel` by `W` (cancelling the shift `L*t`), returning identically after 30 turns.
  - Under the raw tenth mirror `s_10` (`(x, L, f) -> (x, f, L)`), `x_rel` is NOT preserved in general (turning into `x - f*x_0`), and if `x_0` is a root (`h(x_0) = 1`), `s_10` sends `p(x_0)` to a stack thing `(x_0, 0, 1)`. Defining the co-moving frame `f_rel = f - pair8(x, x_0) + L*h(x_0)` gives `(x_rel, L, f_rel) = T_{-x_0}(v)`, and only the shifted tenth mirror `mirror(p(x_0)) = T_{x_0} s_10 T_{-x_0}` preserves `x_rel` while exchanging `L` and `f_rel`.

- **P5 (Energy's two seats)**:
  - In `B' = B + gamma` (`B = (x, L, f)` with `L > 0`, `gamma = (a, 0, m)`), `Delta f = m` (not `pair8(a, T)`), and `M'^2 - M^2 = 2*L*(m - pair8(u, a)) - 2` where `u = x / L`.
  - On-shell absorption (`M'^2 = M^2`, i.e., `pair10(B, gamma) = -1`) requires `m = pair8(u, a) + 1/L`, which holds for all 240 roots `a` at `L = 1` (e.g. `(0, 1, 1)` needs `m = 1`) and for 112 of the 240 roots `a` for `B = (r, 2, 2)` (`L = 2`).
  - Waiting `D` days (`T9^(30*D)`) commutes with `B + gamma`, shifts `Delta f` by `D * pair8(a, T)` (`D` times stack frequency), keeps `M^2 / (2*L)` strictly invariant across all `D` days, and shifts `f` by `L*(pair8(u, T) + 15)` for `B` (Galileo kinetic boost) and `pair8(a, T)` for `gamma` (Galileo Doppler shift).

---

## Results (computed by `sims/run1505/run.py`, saved in `results.json`)

1. **Part 1 (Label drift under a day and across all 256 orientations):**
   - **Bipartite F-first (`T_bip = (1, 0, 0, 3, 0, 2, 0, 1)`, square 30):**
     - SM drifts per level `L`: `c1: +2`, `c2: -4`, `T3: -3/2`, `Y: -5/2`, `Q: -4`.
     - Room-node drifts per level `L`: `node 6: +4`, `node 7: -3`, `node 8: +2`, `closing: -1`. (`heavy - light` drift is `0`.)
     - `dim(T_bip^perp) = 7`; `dim(T_bip^perp intersect V_SM) = 3` (spanned by `2*c1 + c2`, `5*T3 - 3*Y`, and `Q - c2`, or equivalently in row-reduced basis `(2, 1, 0, 0)`, `(3/4, 0, 1, 0)`, `(5/4, 0, 0, 1)` in `(c1, c2, T3, Y)`).
     - `dim(T_bip^perp intersect V_room) = 3`.
     - Orthogonal split of `T_bip` across colour, electroweak, and room: squares `8 + 12 + 10 = 30`, with electroweak part equal to `-3 * w_Q`.
   - **Out-from-hub (`T_hub = (3, 6, 8, 15, 10, 6, 3, 1)`, square 30):**
     - SM drifts per level `L`: `c1: -2`, `c2: -2`, `T3: -3/2`, `Y: -5/2`, `Q: -4`.
     - Room-node drifts per level `L`: `(-1, -1, -1, -1)`. (`heavy - light` drift is `-4`.)
     - `dim(T_hub^perp) = 7`; `dim(T_hub^perp intersect V_SM) = 3` (spanned by `c1 - c2`, `5*T3 - 3*Y`, and `Q - c1 - c2`).
     - Orthogonal split of `T_hub`: squares `8 + 12 + 10 = 30`, with the exact same electroweak part `-3 * w_Q`.
   - **All 256 cuts (`EDGES9` orientations):**
     - `dim(T^perp intersect V_SM) == 3` in all `256 of 256` cuts.
     - **ZERO of 256 cuts** keep any single SM label invariant: `c1` always drifts by `+-2` (`128` each), `c2` by `+-2` (`64` each) or `+-4` (`64` each), `T3` by `+-3/2` (`128` each), `Y` by `+-5/2` (`128` each), and `Q` by `+-1` (`64` each) or `+-4` (`64` each).
     - Across all 256 cuts, the electroweak projection of `T` is `(+-3)*w_T3 + (+-3)*w_Y` (`64` cuts per sign pair), so every cut keeps either `5*T3 - 3*Y` (`128` cuts) or `5*T3 + 3*Y` (`128` cuts), and every cut keeps either `c1 - c2` (`128` cuts) or `2*c1 + c2` (`128` cuts). `heavy - light` is invariant in `128` cuts.

2. **Part 2 (Co-moving / relative labels off the stack):**
   - Verified exact invariance of `Delta_u = x1/L1 - x2/L2`, `L2*x1 - L1*x2`, `x_rel = x - L*x_0`, and `f_rel = f - pair8(x, x_0) + L*h(x_0)` under both `T_bip` (`T9^30`) and arbitrary shift `u_test`, as well as strict additivity across meetings `v1 + v2 = v3` (both `L1 = L2 = 1` and `L = 1` meeting `L = 0`).
   - Inside a day (`T9^k` for `k = 1..30`), `x_rel` rotates by `W` (order 30) and returns identically to `(x_rel, L, f_rel)` at `k = 30`. (For example, `Q_rel` on `v3` cycles through `(-1/3, -1/3, -1/3, 1, 0)` six times.)
   - Under raw `s_10` (`(x, L, f) -> (x, f, L)`), `x_rel` breaks (`x - f*x_0 != x - L*x_0` when `f != L`, e.g. `Q_rel` against `p_e` on `B_u = (r_u, 1, 2)` jumps from `5/3` to `8/3`; against `p_0 = (r_nu, 1, 0)` on `(r_e, 1, 2)`, `(T3_rel, Y_rel, Q_rel)` jumps from `(-1, 0, -1)` to `(-3/2, 1/2, -1)`). Moreover, `s_10` turns a root observer `p_0 = (r_nu, 1, 0)` into a stack thing `(r_nu, 0, 1)`. Even for a square-4 place `p_nr = (x_nr, 1, 1)` fixed by `s_10`, `x_rel` still breaks for any `v` with `f != L`. Only the shifted tenth mirror `mirror(p_0) = T_{x_0} s_10 T_{-x_0}` keeps `x_rel` invariant while swapping `L` and `f_rel`.

3. **Part 3 (Energy's two seats):**
   - Verified `Delta f = m` and `M'^2 - M^2 = 2*L*(m - pair8(u, a)) - 2` for `B' = B + gamma`.
   - On-shell absorption (`M'^2 = M^2`, `pair10(B, gamma) = -1`): `240 of 240` stack roots for `(0, 1, 1)` (`M^2 = 2`, `m = 1`) and `(r_u, 1, 2)` (`M^2 = 2`), and `112 of 240` stack roots for `(r_u, 2, 2)` (`M^2 = 6`) and `(r_u, 2, 1)` (`M^2 = 2`).
   - Verified across `D = 0, 1, 2, 5, 10` days that `T9^(30*D)(B) + T9^(30*D)(gamma) == T9^(30*D)(B + gamma)`, `Delta f(D) = m + D * omega` (e.g. for `(0, 1, 1)` at `m = 1`: `e` with `omega_bip = 3` gives `1, 4, 7, 16, 31`; `u` with `omega_bip = 0` gives `1, 1, 1, 1, 1`; `nu^c` with `omega_bip = 4` gives `1, 5, 9, 21, 41`), `M^2 / (2*L)` is invariant (`1` for `(0, 1, 1)` across all `D`), and `f` shifts by `L*(pair8(u, T) + 15)` on a body (Galileo kinetic boost) and `pair8(a, T)` on a stack thing (Galileo Doppler shift).

---

## Failed predictions and slips

- **P2 (second half) FAILED:** Predicted that at least one (and fewer than 128) of the 256 cuts would keep `Q`, `T3`, `Y`, `c1`, or `c2` alone invariant. In fact, **0 of 256** cuts keep ANY of the 5 individual SM labels invariant. Every cut gives `T3` drift `+-3/2`, `Y` drift `+-5/2`, `Q` drift `+-1` or `+-4`, `c1` drift `+-2`, and `c2` drift `+-2` or `+-4`.
- **Slip caught during inspection:** In the first run, testing raw `s_10` only on `Q_rel` against `p_0 = (r_nu, 1, 0)` gave `-1` before and `-1` after, solely because `Q(r_nu) = 0` while `T3_rel` (`-1 -> -3/2`) and `Y_rel` (`0 -> 1/2`) shifted. Added explicit `T3_rel, Y_rel` and charged observer `p_e = (r_e, 1, 0)` (`Q_rel: 5/3 -> 8/3`) to `run.py` and re-ran.
- **Typo fixed before first successful run:** Fixed an incomplete list-comprehension line in `run.py` on line 606 and a `TypeError` in JSON serialization on line 656.

---

## Limits

- Only linear E8 labels (`pair8(x, w)`) and single-observer relative coordinates `(x_rel, L, f_rel)` were checked; nonlinear / multi-body invariants or observers with `L > 1` were not surveyed beyond the two-body relative tilt `x1/L1 - x2/L2`.
- All physics comparisons (Galileo boost, Doppler shift, rest-frame energy, charge drift) are marked as "shape, not a result". No experimental values are compared.
- Not yet read by a hostile reader.

