# H4 Predictions (written before running `sims/batch28/H4/check.py`)

1. Starting purely from the `8 × 8` Cartan matrix `E8` (Bourbaki node order) and using only Python 3 standard library (`fractions.Fraction`, `itertools`, `math`) in under 200 lines:
   - Constructing all integer vectors `r` with `rᵀ E8 r = 2` (by height / BFS from simple roots) will yield **240** roots (`120` positive, `120` negative), and the highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)`.
   - The standard-order Coxeter element `W = s_0 s_1 ... s_7` will have order **30**, fix the day vector `b = (3, 6, 8, 15, 10, 6, 3, 1)` (`<b> = 30`), and match `physics.tick.day_vector()` (with opposite sign `TickIsThreeClocks.b = -b`).
   - Computing the 30 bits `g_t(r) = <W^t r, θ>` (`t = 0..29`) will give empty tick count `E = #{t : g_t = 0}` and bit count `Q = 30 - E` (`E + Q = 30`), partitioning all 240 roots into the note's 7 count classes:
     `(0,30): 2`, `(10,20): 6`, `(14,16): 60`, `(15,15): 52`, `(16,14): 60`, `(18,12): 50`, `(24,6): 10`.
   - From the bits alone (exact `T_3` and `Y` functionals constructed from root/day pairings in the tick's frame), `q = T_3 + Y` will hold with zero exceptions across all 240 roots.
   - Searching for sets of five mutually-`+1` roots summing to `-b` will find uniquely the five `χ_1..χ_4, χ_X` (`e^c` at the five places), with `b = -(χ_1 + ... + χ_X)`, and sorting all 240 roots by their intersection signature with those five will reproduce the note's kinds (`0: 8 [2 W, 6 gluons]`, `1: 60 Q/Qbar`, `2: 60 d^c/dBar`, `3: 40 L/Lbar`, `4: 30 u^c/uBar`, `5: 12 X`, `χ/χ̄: 10 e^c/eBar`, `mover: 20 nu^c/singlet`).
2. `compare_core.py` will find zero discrepancy between `check.py` and `src/python/physics/` (`physics.e8`, `physics.tick`, `physics.labels`).
