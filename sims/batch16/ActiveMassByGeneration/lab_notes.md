# B2: ActiveMassByGeneration (`sims/batch16/ActiveMassByGeneration/`)

## Searched first
- `.venv/bin/python scripts/registry.py find active mass generation` -> `CRY-582` (Newton's constant in steps, `M = G nu` put in via action = reaction), `MAP-old.md` (`MAT-059`, `MAT-085`, `MAT-090`).
- `.venv/bin/python scripts/seen.py ring_of_9 copies` -> 0 exact matches across all three keywords.
- Follows directly from B1 (`WhatGivesABodyAnActiveMass`), where ONLY Rule (ii) (horizon marking `0 -> 1` with strength `q`, giving `J_BCC(q) = q / (1 + q (G_0 - 1))`) gives active mass `M != 0`.

## What is tested and why
Take every Rule (ii) marking candidate that produced `M != 0` in B1 and evaluate it systematically by particle kind and generation/copy in:
1. **Reading A (`RA`, tick's own frame):** All 240 E8 roots grouped by `(kind, places)` across the 3 light generations/places `{0, 1, 2}` and heavy `{3, 4}`. Test:
   - `q = omega_ring` (`CRY-1106` `<W r, theta> != 0`),
   - `q = omega_ring_H8pull` (`<r, g8^-1 gamma0> != 0`),
   - `q = Q^2`,
   - `q = n_bracket / 240` (56/240),
   - `q = 1` (universal horizon),
   - `q(m)` (put-in rest mass angle `m`).
2. **Reading B (`RB`, old labels):** All 240 E8 roots grouped by `(name, copy)` across copies `cp = 1, 2, 3, 4` (`-d, -u, -e, -nu, -d^c, -u^c, -e^c, -nu^c, ...`). In B1, `RB` copies showed multiple `omega_ring` values for the same fermion name (`[0.4, 0.4667, 0.5, 0.5333]` etc.). Check exact mapping `cp -> omega_ring -> J_BCC(q)`!
3. **The E12 ring of 9 (`H_12`, period 18, `eps_1..eps_9`):** Compute `H_12` orbits on the 240 E8 roots lifted to `E12` (since `H_12^18 = I_12`, every E8 root traverses an orbit of length dividing `18` in `E12`), measure for each root the fraction of ticks along its `H_12` orbit that have **nonzero link coordinates** (`omega_E12_link`) and nonzero `g_H8` (`omega_E12_gH8`), and inspect how those distribute across Reading A places `(0,1,2)` and Reading B copies `(1..4)`.

## Predictions (written BEFORE running)
- **P1 (Reading A):** Every intrinsic `W`-ring quantity (`omega_ring` in both `<W r, theta>` and `<r, g8^-1 gamma0>`, `Q^2`, bracket count `56`, `q=1`) gives the **exact same `M`** for all three light generations (`places 0, 1, 2`) of a given fermion kind (`Q, u^c, d^c, L, e^c`). The places cycle identically under `W^10`, Wait/note: `W` permutes `0->1->2` or `c_still`? Wait: `<W r, theta>` is invariant under `W`! Because `W^10` permutes places `0,1,2`? Let's verify: if `W` permutes places, all roots in a `W`-orbit share one `omega_ring`; if `c_0, c_1, c_2` are cycled by `W^10`, they lie on the SAME `W`-orbit (or symmetric orbits), so `omega_ring` is identical across places `0, 1, 2`!
- **P2 (Reading B):** In Reading B, because `g8` and `W` do not preserve `RB` copy indices `1..4`, different copies `cp = 1..4` sit on different `W`-orbits and therefore get different `omega_ring` (`0.2..0.667`), splitting `M` by copy number ONLY as an artifact of how Reading B labels cut across `W`-orbits — NOT ordered monotonically by fermion mass hierarchy (`e, mu, tau`), and giving zero/non-monotonic hierarchy across `u/d/e/nu`.
- **P3 (E12 ring of 9):** Under `H_12` (period 18), orbits on `E12` fall into sizes dividing `18` (`1, 2, 3, 6, 9, 18`); since `H_12` mixes E8 roots with links and only leaves `126` in `R8` (`g_{H8} == 0`), the orbit-averaged link share `omega_{E12, link}` takes rational values with denominator dividing `18`. Like `omega_ring` in RA, it will cut across `RA` places symmetrically OR split them according to how `H_12` (which breaks `S_3` on `0,1,2` because `c({2}) * c({1,3})` distinguishes node `2`!) aligns with `RA` places! Let's check carefully: in `H_12`, `s_2 s_1 s_3 s_5..s_12` DOES NOT commute with `W`'s 5-cycle on places, so `H_12` could actually give different `omega_{E12}` to different `RA` places `(0,1,2)`! If so, check whether it orders `(m_1, m_2, m_3)` consistently across fermions (`u, d, e, nu`) — prediction: it will NOT match fermion mass hierarchies across quarks and leptons.
- **P4 (Overall):** Only a put-in `q(m)` splits all 3 generations consistently across `u, d, e, nu` in proportion to rest mass angles `m`. None of the geometric horizon-marking rules from the E8 ring or E12 ring of 9 tells generations apart consistently by rest mass angle `m`.
