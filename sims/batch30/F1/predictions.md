# Predictions for F1 (`sims/batch30/F1/`)

Written and closed before writing or running `run.py`.

1. Over the 240 roots of `physics.frame.ROOTS`, `frame(r)` takes at most 60 distinct 4-tuples (`57` predicted from `56 + 1` or similar).
2. Grouping by distinct frame 4-tuples with multiplicity reduces the `240 × 240 = 57,600` check to `< 3,500` pairs, yielding:
   - `608` ordered root pairs differing on one link (always by `±4`),
   - `144` time-like → lighter time-like (`36` per link),
   - `64` `|T| = 6` → `|T| = 2` (`16` per link; `32` with `T = 6 → 2`, `32` with `T = -6 → -2`).
3. Explicit witnesses in `ROOTS`:
   - Time-like shedding: a root with frame `(-6,-5,-4,-3)` shedding `4` on link `0` to a root with frame `(-2,-5,-4,-3)`? Wait: does `(-2,-5,-4,-3)` occur in `ROOTS`? Yes, since `144 / 4 = 36` and `(-6,-5,-4,-3)` is `e^c` at place 1/4, let's check which concrete root pair witnesses time-like shedding and `T=6 → T=2`.
