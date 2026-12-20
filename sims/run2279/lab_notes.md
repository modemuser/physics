# Run 2279: light and the nucleus (counts only)

Explore mode, one round. Question: with `physics.light`, which roots of the nucleus picture (the five places, movers, changer, nucleon roots, opposites, closed fours, `CRY-1872`/`CRY-1873`) are lit and which are dark; does a proton-like root carry `+1` and a neutron-like root `0`; can a closed four change its state by meeting light (a gamma), and what carries the energy away? Counts only (no binding energy, no nuclear spectrum).

## Searched first
- `python3 scripts/registry.py find closed four nucleon places`
- `python3 scripts/registry.py find gamma nucleus proton neutron root`
- `python3 scripts/seen.py closed four nucleon places`
- `python3 scripts/seen.py gamma nucleus proton neutron root`

On file:
- `CRY-1872` and `CRY-1873` (run 2156): the five places `h_i` (`W`-cycled, `<h_i, h_j> = +1`), 20 movers `h_i - h_j`, 20 nucleon roots (`<r, h_i> = +1` on three places and `0` on two, split by even/odd tick bit sums `EO` into 10 proton-like and 10 neutron-like roots in two rings of ten; ten slots as two rings of five), single changer `c = p - n`, 20 opposite lepton roots (`e`, `nu`), and 30 closed fours (`{p1, p2, n1, n2}` pairwise product `0`, six per place, summed root `2 h_i`).
- `CRY-1932` (corrected by `CRY-1958`) and `CRY-1933` (run 2177): Cartan direction `Qdir = s5/6 + c/2`, share `3 Q^2/8`, four neutral place Cartan directions `P_k = h_k - s5/5`; movers shed `P_i - P_j` and are dark to `Q`, while a Cartan direction on a stack level `k delta` sits on one null link `-k n_1` at E12.
- `run 2275` (`physics.light`): exact `Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>` on all 240 roots.

New here: exact census of `physics.light` (`Y`, `T3`, `Q`, lit vs dark) across every object of `CRY-1872`/`CRY-1873`, and exact transition counts of all 30 closed fours under (a) diagonal light pairs `(chi_i, -chi_i)` and `(u2, -u2)`, (b) single light ends `+-chi_i, +-u2` (`r -> r + alpha`), and (c) glued pairs `chi_i - chi_j` (movers) and `+-chi_i +- u2`.

## Definitions (put in for this run)
- Five places: `h_0..h_4 = screen.five_chi()` (day sum `-6`); opposites `-h_i` (day sum `+6`).
- 20 movers: `h_i - h_j` (`i != j`).
- 20 nucleon roots: roots `r` with sorted inner products `[0, 0, 1, 1, 1]` against `h_0..h_4`, split by `EO(r)` (`(-9, 6)` vs `(6, -9)` over one 30-tick day).
- Single changer `c = p - n` for nucleons sharing the same 3-place slot.
- 30 closed fours: unordered 4-sets `{p1, p2, n1, n2}` of 2 proton-like and 2 neutron-like roots with pairwise inner product `0`.
- Transitions of a closed four `F`:
  - **(a) Diagonal light pairs:** Cartan action `[E_alpha, E_-alpha] = h_alpha` (`alpha in {chi_0..chi_4, u2}`), keeping every root fixed (`r -> r`) with weight `<alpha, r>`.
  - **(b) Single light end:** `r -> r + alpha` (`alpha in {+-chi_i, +-u2}`) when `<r, alpha> = -1` (result is a root), checking whether the resulting 4-set is still a closed four.
  - **(c) Glued pairs (`chi_i - chi_j`, `i != j`, i.e. movers; plus `+-chi_i +- u2` roots if any):** replacing one member `r -> r + m` (when `r + m` is a root) and checking whether `{F \ {r}} union {r + m}` is one of the 30 closed fours (and whether a 2-member move reaches another closed four).

## Predictions (written before running)
1. **Lit vs dark census (`physics.light`):**
   - Five places `h_i`: all 5 lit (`Y = +1, T3 = 0, Q = +1`); opposites `-h_i`: lit (`Q = -1`).
   - 20 movers `h_i - h_j`: all 20 dark (`Y = 0, T3 = 0, Q = 0`).
   - Changer `c = u2`: lit (`Y = 0, T3 = +1, Q = +1`); `-c`: lit (`Q = -1`).
   - 10 proton-like roots (`EO = (-9, 6)`): all 10 lit (`Y = +1/2, T3 = +1/2, Q = +1`).
   - 10 neutron-like roots (`EO = (6, -9)`): all 10 dark (`Y = +1/2, T3 = -1/2, Q = 0`).
   - 20 opposite lepton roots (`-p` and `-n`): 10 electron-like (`Q = -1`, lit) and 10 neutrino-like (`Q = 0`, dark).
   - 30 closed fours: every closed four has total charge `Q_total = +2` (two `+1` and two `0`), `Q_sum_root = Q(2 h_i) = +2`.
2. **Closed-four state changes by meeting light:**
   - **(a) Diagonal light pairs `(chi_i, -chi_i)` and `(u2, -u2)`:** **0** root-changing transitions among the 30 closed fours (action is diagonal in E8).
   - **(b) Single light ends `+-chi_i, +-u2`:** `p + (-u2) = n` and `n + u2 = p` change proton <-> neutron (breaking the `2p + 2n` balance, so **0** transitions into another closed four).
   - **(c) Glued pairs `chi_i - chi_j` (movers):** **nonzero** single-member transitions carrying one closed four to another closed four (changing place `h_i -> h_j` or staying at the same place — exact counts computed), while every mover itself is **dark** (`Q = 0`).
3. **What carries the energy away:**
   - Inside one E8, movers change a closed four's root state but are dark (`Q = 0`, orthogonal to `Qdir`, shedding only `P_i - P_j` per `CRY-1933`).
   - A charged gamma (`Qdir`) leaves the E8 root state unchanged (`[E_alpha, E_-alpha] = h_alpha`) and carries energy/momentum away by shifting the **stack level** `m -> m - k` (`k delta = -k n_1`, one null link on E12, `CRY-1932`), or via a combined mover + level-shift reading.

## Results (exact integer and `Fraction` counts; `out.txt`, `results.json`, < 1 s)
1. **Lit vs dark census under `physics.light`:**
   - `five_places` (`5`): all `5` lit (`Y = 1, T3 = 0, Q = +1`); `neg_five_places` (`5`): all `5` lit (`Y = -1, T3 = 0, Q = -1`).
   - `movers` (`20`): all `20` dark (`Y = 0, T3 = 0, Q = 0`).
   - `changer_U2` (`1`): lit (`Y = 0, T3 = +1, Q = +1`); `neg_changer` (`1`): lit (`Y = 0, T3 = -1, Q = -1`).
   - `proton_like` (`10`, `EO = (-9, 6)`): all `10` lit (`Y = +1/2, T3 = +1/2, Q = +1`).
   - `neutron_like` (`10`, `EO = (6, -9)`): all `10` dark (`Y = +1/2, T3 = -1/2, Q = 0`).
   - `electron_like` (`10`): all `10` lit (`Y = -1/2, T3 = -1/2, Q = -1`); `neutrino_like` (`10`): all `10` dark (`Y = -1/2, T3 = +1/2, Q = 0`).
   - `closed fours` (`30`): every closed four has total charge `Q_total = +2`.
2. **Closed-four transitions:**
   - **(a) Diagonal light pairs `(chi_i, -chi_i)` and `(u2, -u2)`:** `0` state changes among the 30 closed fours (`180` nonzero Cartan couplings across `30 x 6` pairs).
   - **(b) Single light ends (`+-chi_i, +-u2`):** `480` root hits (`neutron + u2 -> proton`: `60`; `proton + -u2 -> neutron`: `60`; `neutron + neg_place -> other(Q=-1)`: `180`; `proton + neg_place -> other(Q=0)`: `180`), **`0`** closed-four-to-closed-four transitions.
   - **(c) Glued pairs (`chi_i - chi_j` movers; `+-chi_i +- u2`):** `0` `+-chi_i +- u2` roots in E8; **`0`** single-member mover transitions `r -> r + m` between closed fours (the summed root `2 h_i` cannot shift by one mover `h_a - h_b`); **`120`** two-member opposite mover swaps `(r1 + m, r2 - m)` carrying one closed four to another (all at the same place `h_i`, keeping `2 h_i` fixed), with every mover carrying `Q = 0` (dark).
3. **What carries energy away:**
   - Inside one E8, diagonal light pairs keep the closed four unchanged (`0` transitions), single `+-u2` breaks the `2p+2n` balance (`0` closed-four transitions), and two-member mover swaps (`120` transitions) are dark (`Q = 0`, shedding only the neutral place directions `P_i - P_j` per `CRY-1933`).
   - A charged gamma (`Qdir = (1/6) sum chi_i + (1/2) u2`) carries energy away only via a stack-level shift `k delta = -k n_1` on E12's null links (`CRY-1932`), not by an E8 root transition alone.

## Verdicts
1. **Census (`lit` vs `dark`, `+1` proton-like, `0` neutron-like):** **HELD** identically on all 20 nucleons, 5 places, 20 movers, changer, 20 opposites, and 30 closed fours.
2. **Closed-four transitions:**
   - (a) Diagonal light pairs (`0` transitions): **HELD**.
   - (b) Single light ends (`0` closed-four transitions, `60` `p <-> n` flips): **HELD**.
   - (c) Glued pairs (movers): **PARTIAL / FAILED for single-member shifts**: single-member mover transitions are **`0`** (not nonzero as predicted, because the summed root `2 h_i` prevents shifting a single member by `h_a - h_b`); two-member opposite mover swaps `(r1 + m, r2 - m)` give **`120`** same-place closed-four transitions, all dark (`Q = 0`).
3. **Energy carrier:** **HELD** (charged gamma needs stack-level `k delta` on E12's null links, `CRY-1932`).

## Slips and limits
- No execution slips; counts only, inside one E8 (`E8` root transitions and `CRY-1872`/`CRY-1873` closed fours, no nuclear binding energy or E12 dynamics).
