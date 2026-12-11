# Lab Notes: H4 `CheckItInTenMinutes`

## searched first
- `.venv/bin/python scripts/registry.py find` (`five chi day vector`, `left right chirality Distler`, `neutrino Z fourth dimensionless`) and `.venv/bin/python scripts/seen.py` (`"five chi"`, `"chirality"`, `"neutrino Z"`).
- Checked `src/python/physics/e8.py` (178 lines), `src/python/physics/tick.py` (201 lines), `src/python/physics/labels.py` (206 lines) and `Physics/Tick/TickIsThreeClocks.lean` for `STANDARD_ORDER = (4, 2, 3, 5, 1, 6, 7, 8, 0)` and `Label` attribute names (`T3`, `Y`, `charge`, `counts`, `kind`).

## tested
1. `sims/batch28/H4/check.py` (154 lines, plain Python 3, standard library only: `collections.Counter`, `fractions.Fraction`; zero numpy, zero repository imports):
   - From the `8 × 8` Bourbaki `E_8` Cartan matrix alone, generates all `240` roots (`120` positive, `120` negative), identifies `THETA = (2,3,4,6,5,4,3,2)` as highest positive root.
   - Builds `W` in standard reflection order `(4, 2, 3, 5, 1, 6, 7, 8, 0)`, verifies `W^30 = I` (exact order `30`), computes the 1D kernel of `(W - I)` over `ℚ` normalized by `<THETA, b> = 1`, obtaining `b = (3, 6, 8, 15, 10, 6, 3, 1)` with `<b, b> = 30`.
   - Computes the 30 bits `g_t(r) = <W^t r, THETA>` (`t = 0..29`) for all 240 roots, checks `E + Q = 30` and `sum(bits) = <r, b>`, and prints the 7-class table (`(0,30): 2`, `(10,20): 6`, `(14,16): 60`, `(15,15): 52`, `(16,14): 60`, `(18,12): 50`, `(24,6): 10`).
   - Reconstructs `Y = -sum(bits)/6` and `T3 = sum((-1)^t g_t)/30` purely from the bits, checks `q = T3 + Y` with zero exceptions across all 240 roots.
   - Finds the five `χ` uniquely as the 5 roots with `sum(bits) = -6`, checks pairwise pairings `+1`, `b = -(χ_1+...+χ_X)`, 5-cycle `W(χ_k) = χ_{k+1}`, and exact agreement of `sig(r)` (`kind = how many of χ it meets`) across all 240 roots.
2. `sims/batch28/H4/compare_core.py`: compares `check.py` bit-for-bit against `physics.e8`, `physics.tick`, and `physics.labels`.

## predicted
Saved before running in `sims/batch28/H4/predictions.md`: exact 240 roots, order 30, `b = (3,6,8,15,10,6,3,1)`, 7 count classes, `q = T3 + Y` from bits, unique five `χ` with `b = -(χ_1+...+χ_X)`, exact `kind` counts, and zero diff against `src/python/physics/`.

## results
- `wc -l sims/batch28/H4/check.py`: **154** lines (`< 200`).
- `python3 sims/batch28/H4/check.py` (output saved to `sims/batch28/H4/out.txt`): exited `0`, verified all assertions and printed the exact 7-class table and 5-cycle `chi`.
- `.venv/bin/python sims/batch28/H4/compare_core.py`: exited `0` (`ALL CHECKS PASSED: H4/check.py agrees bit-for-bit with src/python/physics/ (240 roots, W, b, 30 bits, E/Q, T3, Y, q, classes).`).

## slips
- First run of `check.py` failed an `assert` on line 93 (`ip(b, b) == 30`) because normalization initially set `<THETA, b> = 30` instead of `<THETA, b> = 1` (since `ip(THETA, b) = 1`, setting `<THETA, b> = 30` scaled `b` by 30). Fixed `Fraction(30)` to `Fraction(1)`, after which all assertions and `compare_core.py` passed cleanly. Note: the choice of which of the two `W` roots `±(1,2,2,3,2,2,1,1)` carries `T3 = +1` (equivalently the overall sign of `T3` in `(-1)^t` starting at `t = 0`) is a conventional sign of `T3`, matching `src/python/physics/labels.py` via `t = 0` phase `(g_0(w_+) = +1)`.

## limits
- Standard reflection order `(4, 2, 3, 5, 1, 6, 7, 8, 0)` only (`all_orders` conjugate checks are in `F8` Lean). Does not re-verify colour/generation labels inside the 7 classes beyond the `(E, Q)` + meeting-pattern split.
