# Predictions for B1: Every body of four days

Written BEFORE `run.py` or any execution.

1. **The 6 turns of four on `{7, 8, 0}` (`W(A_3) ≅ S_4`):**
   - `S_4` has `6` elements of order `4` (three 4-cycles and their inverses: `s_0 s_8 s_7`, `s_7 s_8 s_0`, `s_0 s_7 s_8`, `s_8 s_7 s_0`, `s_8 s_0 s_7`, `s_7 s_0 s_8` — wait: check which words of length 3 in `{7,8,0}` give all 6 order-4 elements of `W(A_3)`!).
   - Under EVERY one of the 6 turns of four, a root `α` gets the SAME unordered set of 4 day sums `{f_0, f_1, f_2, f_3}` (`CRY-1581`), hence the SAME `T = Σ f_i`, the SAME spread `Σ (f_i - T/4)^2`, and the SAME `m^2 = -⟨v, v⟩ = T^2 - Σ f_i^2`!
2. **Full spectrum of `m^2` over the 240 roots (standard order):**
   - For the 128 old-label matter roots (`OLD` / `OL`), `frame = {F, F+1, F+2, F+3}`, so `m^2 = (3/4) T^2 - 5` (`CRY-1611`), with `T = 4F + 6`!
   - Wait: in `TL` (tick's-frame labels), `C_4` (nodes `{0, 8, 7}` in Bourbaki!) does NOT commute with `gN`! Let's predict:
     - In `OLD` (via `gN`)? Wait: `gN` maps `TL` to `OL`. Wait: `CRY-1615` says in the standard order, the 128 matter roots with `m^2 = (3/4)T^2 - 5` are the **raw `OL`** matter roots (`physics.labels.old_label`), where `T ∈ {±2, ±6, ±10, ±14, ±18}` gives `m^2 = -2, 22, 70, 142, 238` (`m^2 = -2` for the 32 space-like quark states)!
     - Meanwhile, in `TL` (`tick_frame_label`), `m^2` splits within `TL` kinds! Specifically, `TL` `e^c` (`5` roots) will split across multiple `m^2` values (as we saw in `A1` where `4`-frame sums for `e^c` had `3` distinct norms!), and `L, Q, d^c, u^c` will span values from negative (space-like) up to `238` (or `270`? Wait: check max `|T|`!).
3. **All 256 orders (`CRY-1615`):**
   - Across all 256 orders, each order's induced turn of four gives the SAME `m^2` spectrum `{ -2, 22, 70, 142, 238 }` on the 128 `OL` matter roots (with counts `32, 32, 32, 16, 16`?), and on the other 112 roots we will tabulate the exact `m^2` distribution (never varying with order up to root permutation, or wait: `CRY-1615` says `T` on the 128 is `8, 8, 16, 16, 16, 16, 16, 16, 8, 8`!).
4. **Comparison with PDG guide (`sims/run1926/pdg/`):**
   - In `OL`, `m^2 = 238` (`e^c`? Wait: `note.tex` has `T = -18` or `-24`? Let's check exact `m^2` for `OL` `e, e^c, nu, u, d`!), `e` (`T=18`, `m^2=238`) and `e^c` (`T=14`, `m^2=142`) differ (`CRY-1631`), `ν` (`T=6`, `m^2=22`) is heavier than some quarks (`m^2=-2`), and `u` vs `d` are degenerate or split by colour (`space-like` `m^2 = -2` on 1 colour of each)! So `m^2` does NOT order the kinds as measured!
