# Run 1416: Twelve nodes (E12), why the first body kind fails at eleven nodes, and where the smallest body first gets square two

28 Nov 2026. Part of the atlas of the stack and the web. Clean crystal only (`tower.e8`, `tower.stack`, pure Python stdlib). Exact integers and Fractions only.

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (carried out by coordinator before this run):
1. "mirror stack chain eleven twelve": found CRY-273 (run 1414) and CRY-274 (run 1413: eleven nodes, where at k = +-2 only the second kind of square -6 inside vector is reached, never the first/level-1 kind, and the short rule failed at 480 vectors of half-square 9).
2. "complement orthogonal dual class second kind": found CRY-119, CRY-190, CRY-222, CRY-239; nothing yet on twelve nodes' real roots or why the first kind is unreached at eleven nodes.
Run folder `sims/run1416/` checked free via `ls`.

## What is put in

- E8 and the tower's order of its eight nodes (`tower/e8.py`); ninth node (closing node) on node 8; tenth node on the ninth; eleventh on the tenth; twelfth on the eleventh; and for a targeted probe only, thirteenth on the twelfth (a chain after node 8).
- Web coordinates `(x, L, f)` for a 10-vector `t`: `L = t[9]`, `f = t[8] - t[9]`, `x = (t[i] - t[8]*THETA[i] for i in 0..7)`, square `pair8(x, x) - 2*L*f`, half-square `h = pair8(x, x)//2`, web mass-number `m_web = L*f - h` (so `square(y) = -2*m_web`).
- E11 coordinates `(y, k)` with `k = c[10]` and `c[:10] = y + k*omega`, where `omega = (0, 0, -1)` in web coordinates.
- E12 coordinates `(y, k1, k2)` with `k1 = c[10]`, `k2 = c[11]`, and `c[:10] = y + k1*omega`.
- E13 coordinates `(y, k1, k2, k3)` with `k1 = c[10]`, `k2 = c[11]`, `k3 = c[12]`, `c[:10] = y + k1*omega`.
- Exact Kac-Moody real-root test: a square-2 vector is a real root iff all coefficients on the diagram's nodes have one sign (all >= 0 or all <= 0) and repeated mirroring in a node with positive pairing reaches a node root without ever hitting mixed signs.
- Pure-Python enumeration of E8 vectors up to half-square `h = 4` (26,641 vectors) for box checks (`|L|, |f| <= 3`), plus targeted higher-`h` representatives (`h = 9` for `m_web = 3` at `(3, 4)`, and `m_web = 8` representatives at `k = 3`).

## Predictions (written before running run.py)

- **P1 (Why the first kind of m_web = 3 fails at E11).** The ten web mirrors keep `k` fixed and preserve real roots of E11. For `((0, 1, 3), 2)`, the only node with positive pairing is node 11 (`2k - L = +3`), and `s_11` sends `((0, 1, 3), 2)` to `((0, 1, 0), -1)`, which has mixed signs (`L' = 1 > 0, k' = -1 < 0`). Since `(3*r, 3, 4)` and `(r, 1, 4)` lie in the ten-web-mirror orbit of `(0, 1, 3)`, none of them can be real roots of E11. Conversely, for the second kind `((r, 2, 2), 2)`, `s_11` sends it to `((r, 2, 0), 0)`, which is a web root (`k = 0`).
- **P2 (Extension to m_web = 8 at k = 3 in E11, and exact invariant).** At `k = 3` (`m_web = 8`, square `-16`):
  - `(0, 1, 8)` (level-1 kind) and `(0, 2, 4)` (twice `(0, 1, 2)`, multiple) are NOT real roots of E11 (`s_11` gives `k' = -2` and `k' = -1`, mixed signs).
  - `(x_{h=2}, 2, 5)` (level-2 kind, e.g., `x = -omega_1` anti-dominant of `h=2`) will ALSO fail to be a real root of E11 (either `s_11` gives `k' = -1`, or `s_10` then `s_11` lands in `(x_{h=2}, 5, 1)` at `k = 2`, which is in the unreached first kind of `m_web = 3`).
  - `(r, 3, 3)` (level-3 kind, `h = 1`) IS a real root of E11 (`s_11` sends it to `(r, 3, 0), k = 0`).
  - Conjectured invariant for primitive forward inside `y` with `y^2 = 2 - 2k^2` (`k >= 1`): `(y, k)` is a real root of E11 iff the minimal level (equivalently minimal `min(L, f)`) across the ten-web-mirror orbit of `y` is at least `k`. (Wait: we should also test whether any primitive `y` with `L_min >= 2k` exists or behaves differently!)
- **P3 (E12 determinant, signature, split, and mirrors).** `det(C12) = -3`, signature 11 plus and 1 minus. On `(y, k1, k2)`, `square = square(y) + 2*(k1^2 - k1*k2 + k2^2)` (exact on 1000 random pairs). `s_12` sends `(y, k1, k2) -> (y, k1, k1 - k2)` (keeping `y` fixed), and `s_11` sends `(y, k1, k2) -> ((x, L, f + L + k2 - 2*k1), L + k2 - k1, k2)` (exact on 2000 random vectors).
- **P4 (E12 light-line true pair at the same y).** At `A2 = 2` (`square(y) = 0`):
  - Both `(y, 1, 0)` AND `(y, 1, 1)` are real roots of E12 for every forward primitive light-line vector `y` (plus the two pure steps `(0,0,1), (0,1,0)`), exchanged by `s_12`: a genuine same-`y` pair!
  - `(-1, 0)` and `(-1, -1)` are their opposites (backward primitive light-line vectors).
  - At `(0, 1)` and `(0, -1)`, ONLY `y = 0` (node 12 itself and its opposite) is a real root; no nonzero light-line vector `y` is a real root at `(0, +-1)`.
  - `(0, 0)` at `y = 0` is not square 2; `y = 0` at `(1, 0)` and `(1, 1)` are not real roots (mixed signs).
- **P5 (E12 bodies: m_web = 2 and m_web = 3).**
  - For `m_web = 2` (`A2 = 6`): `(2, 1)` and `(1, 2)` reach ONLY the second (level-2) kind `(x_{h=2}, 2, 2)` (since `s_11` sends it to `(x_{h=2}, 2, 1), (1, 1)`, a primitive light-line real root), and NEVER reach the first kind `(0, 1, 2)` (which `s_11` sends to `((0, 1, 0), 0, 1)`, not a real root). The slots `(1, -1)` and `(-1, 1)` are NEVER reached (mixed signs). `(-2, -1)` and `(-1, -2)` are the backward opposites of `(2, 1)` and `(1, 2)`.
  - For `m_web = 3` (`A2 = 8`): the first kind `(0, 1, 3)` is STILL NOT reached at E12 in any `A2 = 8` slot (`(2, 0), (2, 2), (0, 2)` and negatives).
- **P6 (E12 class of three and leave-one-out).** The two non-trivial dual weights of E12 mod lattice are `w_1 = (y=0, 2/3, 1/3)` and `w_2 = (y=0, 1/3, 2/3)`, both of square `2/3` (`2/3 mod 2`). On integer vectors, `(k1 + k2) mod 3` adds under meetings, is fixed by the 10 web mirrors, flips sign (`-> -(k1 + k2) mod 3`) under `s_12`, and maps to `L - (k1 + k2) mod 3` under `s_11`. Leave-one-out gives E11 (omit 12), E10 + A1 (omit 11), E9 + A2 (omit 10), E8 + A3 (omit 9), and finite pieces for 1..8 (E7+A4, E6+A5, D5+A6, A4+A7, A2+A1+A8, A1+A10, A11, D11).
- **P7 (E13 probe for m_web = 1).** The smallest body `(0, 1, 1)` (`m_web = 1`, square `-2`) first gets square-two lattice partners at **13 nodes (E13)**, where `A3 = 4` first appears (`(1, 0, 1), (1, 2, 1), (1, 0, -1)` and negatives). By hand, ALL of these `((0, 1, 1), k1, k2, k3)` at `A3 = 4` will FAIL to be real roots of E13 (`(1, 0, 1)` disconnects or gets mixed signs at node 13; `(1, 2, 1)` reduces to `(1, 0, 1)`; `(1, 0, -1)` has mixed signs).

## Results (run.py, results.json; 56.61 seconds, pure Python stdlib)

### Part 1: Why the first kind of m_web = 3 (and lower-level kinds of m_web = 8) fail at E11

- **P1 held.** The ten web mirrors keep `k` fixed and preserve the set of real roots of E11.
  - `((0, 1, 3), 2)` has positive pairing (`+3`) ONLY with node 11; `s_11` sends it in 1 step to `((0, 1, 0), -1)`, which has mixed signs (`L' = 1, k' = -1`).
  - `((-3*THETA, 3, 4), 2)` reduces in 2 web steps (`node 9` pairing 3 -> `(0, 3, 1)`, then `node 10` pairing 2 -> `(0, 1, 3)`) and hits mixed signs at step 3 on `node 11`.
  - `(3*r_node1, 3, 4)` reduces in 31 web steps to `(0, 1, 3)` and hits mixed signs at step 32 on `node 11`. Checked across all 240 roots `r` of E8: ALL 240 `(3*r, 3, 4)` and ALL 240 `(r, 1, 4)` reduce under the 10 web mirrors to `(0, 1, 3)`, and 0 of 240 are real roots of E11 at `k = 2`.
  - Conversely, for the second kind at `k = 2`: `((-THETA, 2, 2), 2)` goes by `s_11` in step 1 to `((-THETA, 2, 0), 0)` (a level-2 web root) and reaches `node 8` in 31 steps; `(r_node1, 2, 2)` reaches `node 8` in 40 steps; `(x_h3, 2, 3)` reaches `node 8` in 33 steps. All 240 `(r, 2, 2)` and all 6,720 `(x_h3, 2, 3)` are real roots of E11 at `k = 2`.
- **P2 held.** At `k = 3` (`m_web = 8`, square `-16`), tested across all web-mirror families up to `h = 4` (plus `(2*x_h2, 4, 4)` at `h = 8`):
  - `(0, 1, 8)` (`L_min = 1`, `gcd = 1`): 0/1 reached (`node 11` gives `k' = -2` at step 1).
  - `(0, 2, 4)` (`L_min = 2`, `gcd = 2`): 0/1 reached (`node 11` gives `k' = -1` at step 1).
  - `(x_h2, 2, 5)` (`2,160` vectors, all reducing to the single anti-dominant end `(-omega_1, 2, 5)` with `L_min = 2`, `gcd = 1`): 0/2,160 reached (`node 11` gives `k' = -1` at step 1).
  - `(2r, 2, 6)` (`240` vectors, all reducing to `(0, 2, 4)`, `L_min = 2`, `gcd = 2`): 0/240 reached.
  - `(r, 3, 3)` (`240` vectors, all reducing to `(-THETA, 3, 3)`, `L_min = 3`, `gcd = 1`): 240/240 reached (`s_11` gives `(-THETA, 3, 0), k = 0`).
  - `(x_h4, 3, 4)` (`17,520` vectors: `240` reduce to `(-THETA, 3, 3)` and `17,280` reduce to `([-5,-8,-10,-15,-12,-9,-6,-3], 3, 4)`, all with `L_min = 3`, `gcd = 1`): 17,520/17,520 reached!
  - `(2*x_h2, 4, 4)` (`2,160` vectors, `L_min = 4 >= 3`, `gcd = 2`): 0/2,160 reached (`s_11` drops `k = 3 -> k = 1` on a `gcd = 2` vector, which reduces in the web to `(0, 0, 2), k = 1` and fails on `node 11` at step 18).
- **Exact E11 invariant tested:** Across all 169,701 vectors with `k in {1, 2, 3, 4}`, `L, f in -3..4`, `h <= 4`, the real-root test agrees with **0 disagreements** with: for `k >= 1` and forward `y` (`L >= 0, f >= 0, y != 0`), `(y, k)` is a real root of E11 iff `gcd(y) == 1` AND (either `k == 1`, or `k >= 2` with `min(L, f) >= k` across the 10-web-mirror orbit of `y`).

### Part 2: Twelve nodes (E12)

- **P3 held.** `det(C_n) = 9 - n` checked for `n = 8..14` (`1, 0, -1, -2, -3, -4, -5`); `C12` has exact signature 11 plus, 1 minus, 0 zero. Split `(y, k1, k2)` satisfies `pair = web_pair(y1, y2) + 2*k1a*k1b - (k1a*k2b + k2a*k1b) + 2*k2a*k2b` (1000 random pairs) and round-trip exact. `s_12` acts as `(y, k1, k2) -> (y, k1, k1 - k2)` and `s_11` acts as `(y, k1, k2) -> ((x, L, f + L + k2 - 2*k1), L + k2 - k1, k2)` (2000 random vectors).
- **P4 held (true same-y pair at light line A2 = 2).** On the box `|L|, |f| <= 3, h <= 4` (71,053 vectors per slot):
  - `(1, 0)` and `(1, 1)` reach **identical** sets of `y`: 35,282 reached each (35,280 forward primitive with `x != 0`, plus the 2 pure steps `(0,0,1)` and `(0,1,0)`). Targeted `h = 6` (`(x_h6, 2, 3)`) and primitive `h = 9` (`(x_h9_prim, 3, 3)`) are both reached at `(1, 0)` and `(1, 1)`, while `(3*r, 3, 3)` (multiple) is not.
  - `(-1, 0)` and `(-1, -1)` reach the exact opposites (35,282 backward primitive each).
  - `(0, 1)` and `(0, -1)` reach ONLY `y = 0` (`1` vector each: node 12 itself and its opposite; 0 of 71,052 nonzero `y`).
  - Direct E12 mirror walk in `|L|, |f| <= 2, |k1|, |k2| <= 2` found 186,492 vectors, 100% accepted by the reduction test, with 21,842 light-line vectors in each of `(1,0), (1,1), (-1,0), (-1,-1)` and 1 each in `(0,1), (0,-1)`.
- **P5 PARTIALLY FAILED (major surprise at m_web = 2!).**
  - For `m_web = 2` (`A2 = 6`, 75,364 vectors per slot in `|L|, |f| <= 3, h <= 4`):
    - `(2, 1)`: **36,720** reached (2,160 at `(2, 2)`, 17,280 at `(2, 3)`, 17,280 at `(3, 2)`). At `(2, 3)`, the `240` vectors `(2*r, 2, 3)` (first/level-1 kind, `0` reached) split cleanly from the `17,280` second-kind vectors (`17,280` reached). Targeted `(x_h7, 3, 3)` is also reached at `(2, 1)`.
    - `(1, 2)`: **0** reached (FAILED prediction!). `s_12` does NOT swap `(2, 1)` and `(1, 2)`: `s_12` fixes `(2, 1)` (`k1 - k2 = 2 - 1 = 1`) and sends `(1, 2)` to `(1, -1)` (mixed signs at step 1 on node 12!).
    - `(-2, -1)`: **36,720** reached (backward opposites of `(2, 1)`); `(-1, -2)`, `(1, -1)`, `(-1, 1)`: **0** reached.
    - First kind `(0, 1, 2)` at `(2, 1)` fails at step 3 on `node 12` (`(0,1,2),(2,1) -> (0,1,0),(0,1) -> (0,0,1),(0,1) -> (0,0,1),(0,-1)`).
  - For `m_web = 3` (`A2 = 8`, 27,364 vectors per slot in `|L|, |f| <= 3, h <= 4`):
    - `(2, 0)` and `(2, 2)` form a **same-y pair** (exchanged by `s_12`): 13,680 reached each (240 at `(2, 2)`, 6,720 at `(2, 3)`, 6,720 at `(3, 2)`). `(-2, 0)` and `(-2, -2)` reach 13,680 backward each. `(0, 2)` and `(0, -2)` reach 0.
    - First kind `(0, 1, 3)` and `(3*r, 3, 4)` reach `False` in ALL 6 `A2 = 8` slots (still unreached at E12).
- **P6 held.** Dual weights `w11 = (y=0, 2/3, 1/3)` and `w12 = (y=0, 1/3, 2/3)`, both of square `2/3`. `s_12` flips `(k1 + k2) mod 3` (`-> -(k1 + k2) mod 3`) and fixes the dual cosets mod lattice; `s_11` sends `(k1 + k2) mod 3 -> L - (k1 + k2) mod 3`. Leave-one-out table verified for all 12 omissions (omit 12: E11; omit 11: E10 + A1; omit 10: E9 stack + A2; omit 9: E8 + A3; omit 8..1: E7+A4, E6+A5, D5+A6, A4+A7, A2+A1+A8, A1+A10, A11, D11).

### Part 3: E13 (and E14) probe for m_web = 1

- **P7 held.** `A3 = 4` has 6 vectors (`[1,0,1], [1,2,1], [1,0,-1]` and negatives). E13 is the first diagram where `(0, 1, 1)` (`m_web = 1`, square `-2`) has square-2 lattice partners, and **0 of 6** are real roots of E13 (`[1,0,1]` fails at step 3 on node 13; `[1,2,1]` reduces to `[1,0,1]` and fails at step 4; `[1,0,-1]` and the negatives have initial mixed signs). Same 0/6 for `(r_node1, 2, 1)` and `(x_h3, 2, 2)`. In E14 (`A4 = 4`, 30 slots), `(0, 1, 1)` ALSO reaches **0 of 30**. Meanwhile at E13 for `m_web = 2` (`A3 = 6`), `(0, 1, 2)` still reaches 0, while `(x_h2, 2, 2)` reaches 3 slots.

## Failed predictions, slips, and limits

- **Failed prediction (P5, `m_web = 2` at `(1, 2)`):** I predicted `(2, 1)` and `(1, 2)` would both be reached and exchanged by `s_12`. In fact `s_12` keeps `(2, 1)` fixed (`k1 - k2 = 1`) and sends `(1, 2)` to `(1, -1)` (mixed signs), so `(1, 2)` reaches **0** vectors out of 75,364; only `(2, 1)` and `(-2, -1)` are reached for `m_web = 2` in E12.
- **Slip (run aborted and fixed):** In the first draft of `run.py`, the E11 invariant check exempted only `L*f == 0` at `k = 1` rather than all `k = 1` light-line vectors (`m_web = 0`), producing 70,320 false disagreements because `L_min = 0` for every forward light-line vector. Fixed in `run.py` before completion.
- **Limits:** Box checks up to `h = 4`, `|L|, |f| <= 3` (and `-3..4` for E11 invariant check), with targeted checks at `h = 6, 7, 8, 9`. Not read by a hostile reader. No Lean proof.

