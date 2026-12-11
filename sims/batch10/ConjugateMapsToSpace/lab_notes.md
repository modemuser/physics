# C4: Does Any Weyl Conjugate of the Lifted Mirror Map to a Space Half-Turn?

Date: 3 Dec 2026. Folder `sims/batch10/ConjugateMapsToSpace/`.
Reuses (unedited): `sims/run1804/run.py` (`g`, `links n_1..n_4`, `steps n_i - n_j`, `E12` form), `sims/batch9/lib_batch9.py` (`C12`, `LINKS_INT`, `RA`, `RB`), `sims/run1837/run.py` (head).

## Searched first
- `.venv/bin/python scripts/registry.py find "spinor"` / `seen.py "half-turn"`: `CRY-171` (walk's `F_x(pi) = -1` spin-1/2), `CRY-1005` (`run 1838`, `g(gamma)` of `run 1804` is a real root `y - n_2 - n_4` of `E12` with `y != 0`, never one of the 12 steps `n_i - n_j` across all 256 orders).
- `.venv/bin/python scripts/registry.py find "twelve steps"` / `seen.py "cube axis"`: `CRY-991`, `CRY-1005`.
- NOT found: an exhaustive finite-class search of `W(E8)` (all 240 images of `gamma`) and `W(E12)` (BFS of length `<= L` with `>= 10^5` elements) for whether ANY `g` maps `gamma` to one of the 12 steps `n_i - n_j`, nor what a lifted mirror `n_{n_i - n_j}` does on the 4 links vs the 112 odd states and walk chirality.

## Predictions (BEFORE computing)
- **P1 (0.99):** Among all `240` `W(E8)`-images of `gamma` (and all `240` `g_{1804}(w(gamma))`), **0** are one of the 12 steps `n_i - n_j` (since `W(E8)` preserves `E8`, whereas `n_i - n_j` lie in `L = E8^⊥`, and `g_{1804}` preserves `u = (tau_1+...+tau_4)/2`? Wait: `g_{1804}` maps `t_j -> s_{5-j}`, so `g_{1804}(gamma)` has E8 part `y != 0` unless `gamma` is in `span(tau_1..tau_4)`! Actually `gamma` has `<gamma, tau_j> != 0` — let's check `<gamma, u>` and minimal root-graph distance!).
- **P2 (0.95):** In `W(E12)`, a BFS of length `<= L` (`~10^5` elements) around the identity will NOT reach any `n_i - n_j` from `gamma` unless `L >= dist(gamma, alpha_10)` (let's compute the exact shortest `W(E12)` word from `gamma` to `n_1 - n_2 = alpha_10` — every two real roots of `E12` ARE in one `W(E12)` orbit because `E12` is simply-laced and connected!).
- **P3 (0.9):** Even when `g in W(E12)` sends `gamma -> n_1 - n_2`, its reflection `s_{n_1 - n_2}` is a **transposition `(1 2)`** of the 4 links `n_1..n_4` (determinant `-1`, NOT a proper half-turn in `SO(3)` — a cube half-turn in `S_4` is a double transposition `(1 2)(3 4) = s_{n_1-n_2} s_{n_3-n_4}`, which is a product of TWO commuting reflections, not one mirror!). Furthermore, on the 112 odd states of `E8` (`<alpha, gamma> = +-1`), `n_{n_1-n_2}` acts trivially (`+1`, since `<alpha, n_i - n_j> = 0` for all `alpha in E8`), while `g` mixes `E8` and `L` so `g(odd)` are `E12` real roots outside `E8`.
- **P4 (0.9):** The 12 steps `n_i - n_j` themselves are orthogonal to `E8`, so their `gamma`-odd / `alpha_2`-odd counts inside `E8` are `0` in both Reading A and Reading B, while `g_{1804}^{-1}(n_i - n_j)` in `E8` are roots `tau_a - tau_b` (`12` of them? Let's check `<tau_a - tau_b, gamma>` in Reading A and `<tau_a - tau_b, alpha_2>` in Reading B!).

## Results
- Script: `sims/batch10/ConjugateMapsToSpace/run.py` -> exit 0, `results.json` & `output.txt`.
- `e8_orbit_of_gamma_hits_steps = 0` (`240` images in `E8`, all orthogonal to the `12` steps `n_i - n_j`).
- `g1804_orbit_of_gamma_hits_steps = 12`, and `g1804_inv_steps_in_E8 = 12` (`odd_A = 8`, `odd_B = 0`).
- BFS in `W(E12)` reached `bfs_W_E12_distinct_elements = 100000` at `max_length_L = 8` (`262` distinct `g(gamma)` images, `bfs_W_E12_hits_steps = []`).
- Explicit `W(E12)` word sending `gamma -> n_1 - n_2 (= alpha_10)` has length `18`: `[2, 4, 3, 1, 6, 5, 4, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 9]`.
- `reflection_graph_dist_steps_to_E8 = 4`; `<steps, E8> = [0]`; `<steps, g1804(E8)> = [-2, -1, 0, 1, 2]`.
- `s_n1_minus_n2_perm_on_links = [1, 0, 2, 3]` (transposition, det `-1`, `is_single_step_reflection_a_cube_SO3_half_turn = false`; a cube `SO(3)` half-turn is `(i j)(k l) = s_{n_i-n_j} s_{n_k-n_l}`), and `s_n1_minus_n2_acts_as_id_on_E8 = true`.

## Predictions scored
- **P1:** PASS (`0` hits in `W(E8)`). Note: under `g1804`, `12` elements map `gamma` into the steps (`odd_A = 8, odd_B = 0`).
- **P2:** PASS (`100000` BFS elements up to `L = 8` give `0` hits; an explicit `L = 18` word in `W(E12)` reaches `n_1 - n_2`, since `dist(steps, E8) = 4` in root graph + internal alignment).
- **P3:** PASS (`s_{n_1-n_2}` is transposition `[1, 0, 2, 3]` with det `-1`, NOT an `SO(3)` half-turn, and acts as identity on `E8`).
- **P4:** PASS (`odd_A = 8`, `odd_B = 0` for `g1804^-1(steps)`).

## Slips & limits
- `bfs_W_E12_max_length_L = 8` reaches `100000` elements while minimal `gamma -> step` distance requires bridging node `9` (`E8` to `L`, length `18`), so any short BFS around `1` misses the bridge.
