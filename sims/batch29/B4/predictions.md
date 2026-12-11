# Predictions for B4: Left and right as one body

Written BEFORE `run.py` or any execution.

1. **Joined `(a_L, b_R, h)` combined as a 4-frame body:**
   - First, `v(a_L)` and `v(b_R)` individually in `TL` vs `OL`:
     - In `TL`, `a_L + b_R + h = 0` gives `v(a_L) + v(b_R) + v(h) = 0` identically (aligned)! Wait: so `v(a_L) + v(b_R) = -v(h)`!!
     - That is an exact identity of linearity (`v(α + β) = v(α) + v(β)`)! Thus the aligned combined body `v(a_L) + v(b_R)` is literally `-v(h)`, whose `m^2` is the `m^2` of the neutral Higgs-type root `h` (`-v(h)` is NOT one mass — it takes whatever `m^2(h)` values `L0` takes under `C_4`, and depends on `h`!).
     - What about averaged over the 4 cyclic shifts `CRY-1520`? By `CRY-1520` / `physics.frame.averaged`, for `OL` ladder frames `v(a_L)` + `v(b_R)` gives `m^2 = (3/4)(T_L + T_R)^2 - 10` (when both are ladders!). For `e` in `OL`, `T(e_L) = 18` (`F=3`), `T(e_R) = 14` (`F=2`, or `-14` if opposite), so `T_L + T_R = 32` or `4`, giving `(3/4)(32)^2 - 10 = 758` (or `2`) — check exact values for all `e, u, d` in both `TL` and `OL`!
     - Wait: in `TL`, `a_L` and `b_R` are NOT ladders of `C_4` (except in `OL`), so `v(a_L) + v(b_R)` across the 4 relative shifts can take multiple values across places `1, 2, 3`! Let's check!
   - Second, placing `(f(a_L), f(b_R), f(h), 0)` on the 4 links (`f_L + f_R + f_h = 0` so `T = 0`, `m^2 = -Σ f^2 < 0`: ALWAYS space-like!) or `(f(a_L), f(b_R), f(a_L), f(b_R))` (`T = 2(f_L + f_R) = -2 f_h`, `m^2 = 2(f_L + f_R)^2 - 2(f_L^2 + f_R^2) = 4 f_L f_R`, which is `-72` for `e`, `+8` for `d`, `-16` for `u` — blind to generation!).
2. **Does it give one mass?**
   - In `TL`, `v(a_L) + v(b_R)` (aligned) equals `-v(h)` (`m^2` depends on `h`'s place pair), and averaged over shifts gives a spectrum by place pair; in `OL` (`e_L` vs `e_R` of the same copy), `C_4` cycles copies `1..4`, so `v(e_L)` and `v(e_R)` of copy 1..4 lie on the same `C_4`-orbit shifted by 1 step, giving ONE averaged `m^2` per kind (`e, u, d`)! Let's verify both labellings!
