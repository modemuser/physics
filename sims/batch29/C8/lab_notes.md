# C8 Lab Notes

Script: `sims/batch29/C8/run.py` -> `sims/batch29/C8/out.txt` (exact integer/`Fraction` arithmetic + `sims/run1926/pdg/*.json` guide check).

Prediction check:
- Prediction 1 (PDG 9 inequalities): **Held** (`9/9` verified on PDG guide files).
- Prediction 2 & 3 (best score of uniform `B9` `(2,3,4)` links / `A8` `k`-subsets / per-sector link assignments with fixed `TL` kind): **Slightly exceeded uniform ceiling guess (`8/9` instead of `7/9`)**, because ordering `m^2(e^c) > m^2(u^c) > m^2(d^c)` satisfies BOTH `c > s` and `t > b` in addition to all 6 intra-sector monotonicities (`8/9`), leaving ONLY `u < d` failed (`m^2(u)=32 > m^2(d)=8`). Flipping `u < d` violates `c > s` and `t > b` (`7/9`). Even allowing independent link permutations across `(e, u, d)` sectors stays capped at `8/9` because monotonicity `d < s < b` forces `(2, 3, 4)` link order in every sector. Note: unrestricted 3-subsets of `B1` `4`-link `m^2` per sector gives `0` hits because `u` has only `{12, 192}` (`|f|=1,4`) and `d` only `{12, 48}` (`|f|=1,2`) in `TL` — neither has 3 distinct values!
