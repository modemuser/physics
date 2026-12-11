# Lab Notes: B3 — Bodies of roots on different links

## Searched first
- `.venv/bin/python -B scripts/registry.py find "four different roots" "perpendicular" "four links"` -> `CRY-1691`, `CRY-1660`, `CRY-1619`.
- `.venv/bin/python -B scripts/seen.py "perpendicular" "four links"` -> `CRY-1691`.

## Tested and predicted
Exhaustively enumerated 4-tuples `(r_1, r_2, r_3, r_4)` on the 4 links for: (1) electron pools `{e_L, e_R}` in `TL`, `OLD`, and `OL` (both `CRY-1691`-perpendicular and unrestricted), (2) 4 `OL` copies of one kind, and (3) a generation's 16 (`OL` copies `1..4`) partitioned into 4 groups of 4. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Prediction 1 (Confirmed):** There are **ZERO** mutually perpendicular 4-tuples (`⟨r_i, r_j⟩ = 0` for `i ≠ j`) in `{e_L, e_R}` in `TL`, `OLD`, or `OL` (and even with conjugates `{L(-1), e^c, Lbar(+1), ebar(-1)}`!).
- **Prediction 2 (Confirmed):**
  - Unrestricted `TL {L(-1), e^c}` (50,625 tuples) gives **3** link `m^2` values: `-54` (`35,000`), `108` (`15,000`), and `432` (`625`) — two positive (`432, 108`) and one space-like (`-54`), with `24` distinct `E_{12}` values. Same 3 link `m^2` values for `OLD {e, e^c}`.
  - Four `OL` copies `(1, 2, 3, 4)` of one kind have all mutual `⟨r_i, r_j⟩ = +1` (`E_8 = 20`) and reproduce `B1` (`e: 238, e^c: 142, ν: 22, ν^c: 70`).
  - Partitioning a generation's 16 (`OL` copy `k`) into 4 blocks of 4 (leptons + 3 quark colour-anticolour pairs) gives `link m^2 = (432, 48, 48, 432)` for copies `1..4` (`E_{12} = -240, +144, +144, -240`, so copies 2 and 3 are space-like!).

## Slips and limits
Initial 4-block partition of the 16 accidentally used 7 `(p_1, p_3)` colour keys instead of 4; fixed to pair each quark colour with its anticolour (`4` blocks of `4` roots each) before final `out.txt`.
