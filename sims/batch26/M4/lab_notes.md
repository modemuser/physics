# Batch 26 M4 & M6 Prep: 30-tick powers, stack indexing, and CS5 vs TwoFivesR (`sims/batch26/M4`)

Machine side: E8 and E9 stack.

## Searched first
- Read `src/python/physics/tick.py`, `src/python/physics/labels.py`, `TwoFivesR.lean`, `TheSquareOnTheStack.lean`, `CRY-1508`, `CRY-1509`.

## Tested
1. Check `TwoFivesR.c5` against `src/python/physics/labels.py`'s `CS5`: are they identical?
2. Check `Nine.ofPair` / `DayOutFromHub` stack tick action vs `CORE-PAPER.md` line 97 (`g_t(alpha) = <W^t alpha, theta>`, `level_{t+1} = level_t - g_{t+1}`).

## Predictions (before running)
1. `TwoFivesR.c5` equals `src/python/physics/labels.py` `CS5` up to permutation (ordered as `(3, 2)` in `TwoFivesR`: `c5 0..2` vs `CS5[0..2]`).
2. `Nine.step` / `DayOutFromHub.Mc9` shifts level `n -> n + pair v theta`? Wait: `s_theta` on `E9` sends `ofPair h n` to `ofPair (mir θ h) (n + pair h θ)` (`FourSeats.closing_frame`), so `W_E9` (which applies `c8` first and `s_theta` last) sends `n` to `n + pair (c8 *ᵥ h) θ = n - pair (W *ᵥ h) θ`! Let's check the exact sign!

## Results, slips, limits
(To be filled after run.)
