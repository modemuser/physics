# B9 `SpeedLawForAllOrders`: Speeds |f|/30 and |A - B|/30 across all 256 reflection orders

Date: 3 Dec 2026. Folder `sims/batch11/SpeedLawForAllOrders/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact integers / `Fraction` for all `256` reflection orders of the nine reflections (`W_bt`, rings, `A`, `B`, `f`, charpoly speeds `|f|/30` and `|A - B|/30`), cross-checked against `sims/run1816/run.py` and `Physics/Tick/NoFamilySafeTickFrame.lean`. Double precision only for eigenvalue spot checks against `CRY-1026 V*(gk)` (`< 1e-13`). No Lean, registry, git.

Reuses (imported, unedited): `sims/run1816/run.py` (`BITS`, `EDG`, `TICK`, `order_of`), `sims/batch9/lib_batch9.py` (`ROOTS`, `C8`, `CM`/`C12`, `RA`, `RB`), `sims/run1826/run.py` (Reading A frame builder for any `W`), `Physics/Tick/NoFamilySafeTickFrame.lean` (`entries256`, `256`-order orientations).

## Searched first
- `registry.py find "CRY-1026"`, `registry.py find "256"`: `CRY-1026` (`run 1845`, outward order only: `V*(gk)` speeds are `|f|/30` x3 and `|A-B|/30` x1); `CRY-979` (`run 1827`, all `256` orders: forces in tick's frame + generations on seats excluded in all `256`); `NoFamilySafeTickFrame.lean` proves `256` orientations cover all `9!` reflection orders and gives `entries256`.
- `seen.py "SpeedLawForAllOrders"`, `seen.py "speed histogram"`: `0` hits.

## Tested (all 256 orientations of the nine reflections)
For every orientation `bt in {0, 1}^8` (`256` orders of `1..9`):
1. Build `T_bt` (`12 × 12` integer matrix in `E12`, `c_bt = W_bt` on `E8`: wait — use `run1816`'s exact `12 × 12` matrix `TICK[bt]`!! Extract `W_bt = E8 block` and `L`-shift/bit `g_bt(alpha)` on all `240` roots, checking against `NoFamilySafeTickFrame.entries256`!).
2. For all `240` roots: compute `W_bt`-orbits (rings of length `L`), tick gains `g_bt(r)` along each ring, exact parity `A` (even ticks `t = 0, 2, ...` mod 30) and `B` (odd ticks `t = 1, 3, ...` mod 30) using `CRY-1024`'s `L`-averaged gain formula (repeat `30/L` times to a 30-tick day: `A = sum_{t even} g_{t mod L}`, `B = sum_{t odd} g_{t mod L}` — notice `A = B = f/2` whenever `L` is odd because `(t + L)` flips even/odd parity!), `f = A + B`, and the 1st-order `V*(gk)` speeds `|f|/30` (mult 3) and `|A - B|/30` (mult 1) + exact charpoly check (`((w^2 - (f/30)^2 |q|^2))^3 (w^2 - ((A-B)/30)^2 |q|^2)`).
3. Compare the `256` orders on:
   - Ring length / `(L, A, B, f)` multiset and speed histograms (`(|f|/30, |A-B|/30)` over all `240` roots), light-speed (`speed == 1`) count, standing (`f = 0` in odd rings = `26`? Check!), and slowest nonzero speed (`1/30`?).
   - Tabulate by particle kind in BOTH **Frame A** (relabelling each order by its own `W_bt`-frame: `c_still` / `b_bt` -> `Q, L, dbar, u^c, e^c, g, W, nu^c`, using `run1826`'s builder or exact `b_bt, gamma_bt`!) and **Frame B** (fixed old labels `RB` + hubless turn, showing how `W_bt` cycles old labels across the rings of `(L, A, B)`), explicitly listing the electron and neutrino rings and speeds in both frames.

## Predictions (written BEFORE running)
1. **Conjecture from `CRY-979` & `run1816` conjugacy (`S_{source->sink}`):**
   - Look at `run 1816` (`NoFamilySafeTickFrame`): ALL `256` orientations of a tree diagram (`E9` is a tree? Wait: `E12` or `E9` (`1..9`) is a **tree** with `8` edges!) are **conjugate in `W(E9)`** (`W(E8)`? Wait: `1..9` IS `E9` = `E8^(1)` (`beta = -theta - n_1` is node `9`!), a tree with `8` edges (`A..H`) — NO CYCLES!!)! Wait: wait — `s_1..s_9` in `run 1816` (`EDG = [(4,3),(3,1),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9)]`): because `1..9` is a tree, ANY two Coxeter elements (`256` acyclic orientations) are **conjugate in `W(E9)`**, wait: does that conjugacy in `W(E9)` stay inside `W(E8)` (`s_1..s_8` only) or mix node `9` (`s_9` = `-theta - n_1`)?!
   - Look closely! In `run 1816` (lines 71–99), reversing an edge on node `9` multiplies by `s_9` (changing the split bit `n_1` / `L`), which changes `g_bt(alpha)` by shifting the `L` direction, OR wait: `c_9` has `8` edges `(1..9)` -> `9` IS a leaf of the tree (`(8, 9)` only)! Conjugating by `s_9` sends `s_9 ...` to `... s_9`, and in `W(E9)` (`E8` + `n_1`), `s_9` flips the null root `n_1`? Let's check! When edge `(8, 9)` (`H`) is flipped (`1` vs `0`), wait: `c_8` on `E8` depends ONLY on edges `A..G` (`7` edges -> `2^7 = 128` orientations of `E8`!), while edge `H` flips `s_9` first vs last (`c_9 = W_8 s_9` vs `s_9 W_8`, which are inverses/conjugates on `E8` up to `s_{W_8(-theta-n_1)}`!).
   -Wait: ALL `128` orientations of `E8` (`c_8^{(A..G)}`) are **mutually conjugate in `W(E8)`** (Steinberg's theorem: all Coxeter elements of a finite Weyl group are conjugate)! So what does edge `H = (8, 9)` do?! It swaps whether `s_9` runs before or after `s_8`, which turns `W_bt(alpha)` from `s_{theta_bt} c_8^{(bt)}` into `c_8^{(bt)} s_{...}` — ALWAYS a reflection in a root times a Coxeter element, **conjugate in `W(E9)`**? Wait: let's test ALL `256` explicitly!
   - Prediction: Because `s_1..s_9` is a tree and all `128` `E8` Coxeter elements are `W(E8)`-conjugate (and flipping edge `H` conjugates by `s_9` in `W(E9)` or flips `t <-> -t`!), expect **ALL `256` orders** to have the **EXACT SAME `(L, |A|, |B|, |f|, |A-B|)` speed histogram** (`30` `|f|/30` values, `26` standing `f = 0` in odd rings, `2` at `|A - B|/30 = 1` = light's speed on `ring 22`, slowest nonzero speed = **`1/30`**, `60` roots in `(L=30, |f|=1)`!!). Wait: let's check if ANY edge flip in `H` changes `(A, B)` signs (`(A, B) -> (-A, -B)` keeps `|f|` and `|A-B|` unchanged!), OR if `W_bt` on `240` roots falls into `1` or `2` conjugacy classes on `E8`! Wait: check `ring 22` (`L = 2, f = 0, |A-B|/30 = 1`) and standing `f = 0` odd-ring roots (`26`) and Frame A / Frame B kinds across ALL `256` orders explicitly — zero guesswork!

## Results
- **Exact speed-law invariance across ALL `256` reflection orders (`results.json`, `out.txt`):**
  - Distinct `|f|/30` histograms across `256` orders: **`1`** (`|f| = 0: 28, 1: 60, 2: 60, 3: 40, 4: 30, 5: 12, 6: 10`).
  - Distinct `|A - B|/30` histograms across `256` orders: **`1`** (`|A - B| = 0: 126, 15: 112, 30: 2`).
  - Distinct `(L, |f|, |A - B|)` ring signatures across `256` orders: **`1`** (identical multiset on all `256`!).
  - **Light-speed (`speed = 1`):** exactly **`2`** roots (ring `L = 2, f = 0, |A-B|/30 = 1`) in ALL `256` orders.
  - **Standing (`f = 0`) in odd rings:** **`26`** roots (`4` rings of `L=5` + `2` rings of `L=3`; `28` total with `f = 0`) in ALL `256` orders.
  - **Slowest nonzero speed:** **`1/30` of light** (`|f| = 1`, `60` roots in two `L = 30` rings) in EVERY ONE of the `256` orders.
- **Frame A vs Frame B particle kind dependence across `256` orders:**
  - **Frame A (`W_bt`'s own frame):** **`1` unique class across all `256` orders** (completely invariant!).
    * `Q, Qbar` (`L=30`): `|f|/30 = 1/30` (x3), `|A-B|/30 = 1/2` (x1) (**slowest moving**);
    * `d^c, dbar` (`L=15`): `2/30` (x3), `0` (x1);
    * `L, Lbar` (`L=10`, left-handed `e, nu` doublet): **`3/30 = 1/10` (x3), `1/2` (x1)**;
    * `u^c, ubar(u)` (`L=15`): `4/30` (x3), `0` (x1);
    * `X` (`L=6`): `5/30 = 1/6` (x3), `1/2` (x1);
    * `e^c, ebar` (`L=5`, right-handed `e^c`): **`6/30 = 1/5` (x3), `0` (x1)**;
    * `W` (`L=2`): **`0` (x3), `1` (light speed, x1)**;
    * `nu^c/singlet` (`L=5`, 20 roots) and `gluon` (`L=3`, 6 roots): **`0` (`f = A = B = 0`, all `26` odd-ring standing roots)**.
  - **Frame B (fixed old labels):** **`32` distinct classes of `8` orders each** (`32 x 8 = 256`), permuting which ring `(L, |f|, |A-B|)` each copy `1..4` falls on. For instance in the outward-order `8`-order class: `e[1]` runs at `6/30` (`L=5`), `e[2]` at `5/30` (`L=6`, `+1/2`), `e[3]` at `4/30` (`L=15`), `e[4]` at `3/30` (`L=10`, `+1/2`), while `nu[1..4]` sit at `3/30, 2/30, 1/30, 0` (`L=10, 15, 30, 5`) and `nu^c[1..4]` at `1/30, 2/30, 3/30, 4/30`. Every class of `8` permutes `[1..4]` among those same ring speeds (`frameB_elec_nu_classes = 32`).

## Slips & Limits
- Caught in script: had to match `run1816`'s `1..9` edge orientations (`EDG16`) to `run1826`'s `0..8` orientations via induced edge orientation rather than raw `order_of` tuple (since independent nodes `1, 5` commute), and used `f = -fv26` (since `g_bt = <W r, theta>` sums to `bPos = -b_A`).
- Limit: `A, B` parity sums follow `CRY-1024`/`CRY-1026`'s `L`-averaged 30-tick repeat (`t = 0..29` even vs odd); full `V*(gk)` 1st-order charpoly check from `CRY-1026` was used directly (`|f|/30` x3, `|A-B|/30` x1).
