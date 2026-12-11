# Predictions for B9: E10 and E11 on the way

Written BEFORE `run.py` or any execution.

1. **2-link (`E_{10}`) and 3-link (`E_{11}`) bodies vs 4-link (`E_{12}`):**
   - For any `k` null links `n_1..n_k` (`⟨n_i, n_i⟩ = 0, ⟨n_i, n_j⟩ = -1` in `E_{8+k}`), `⟨Σ f_i n_i, Σ f_i n_i⟩ = Σ f_i^2 - T^2 = -m^2` has the exact same algebraic formula `m^2 = T^2 - Σ f_i^2 = 2 Σ_{i<j} f_i f_j`!
   - **On 2 links (`E_{10}`):** `m^2 = 2 f_1 f_2`.
     - For `2`-subsets of a `B1` 4-frame `{F, F+1, F+2, F+3}` (`OL` matter): `m^2` is positive ONLY if `f_1, f_2` have the same sign (`> 0`); when `F ∈ {-3, -2, -1, 0}`, some pairs have opposite signs or `0`, giving `m^2 ≤ 0`! For `e` (`{3,4,5,6}`): `2 f_1 f_2 ∈ {24, 30, 36, 40, 48, 60}`!
     - For latch pairs `(f(α), f(s_1 α))` or `(α, -α)` (`2 f (-f) = -2 f^2 ≤ 0`): all space-like or null.
   - **On 3 links (`E_{11}`):** `m^2 = 2(f_1 f_2 + f_1 f_3 + f_2 f_3)`.
     - Under the turn of three (`s_7 s_8` orbits): `s_7 s_8` cycles copies `1, 2, 3` (`OL`) and fixes copy `4`! So on `OL` copies `1, 2, 3` (`{F, F+1, F+2}`? Wait: let's check which three of `{F, F+1, F+2, F+3}` `s_7 s_8` cycles!), all 3 copies in a 3-cycle get the SAME `m^2 = 2(f_1 f_2 + f_1 f_3 + f_2 f_3)`, while copy `4` is fixed (`(f_4, f_4, f_4)` -> `m^2 = 6 f_4^2`)!
     - On 3-subsets of the 4-frame `{F, F+1, F+2, F+3}`: e.g. for `e` (`{3,4,5,6}`), removing `6, 5, 4, 3` gives 3-link `m^2 ∈ {94, 114, 130, 148}` (Wait: `3*4+3*5+4*5 = 47 -> 94`, `4*5+4*6+5*6 = 74 -> 148`)!
2. **Does a generation ladder appear as "a body on 2, 3, 4 links"?**
   - In `m^2` for a single kind (e.g. `OL` `e`: `m^2_2 = 24..60`, `m^2_3 = 94..148`, `m^2_4 = 238`; or under `gN^{-1} C_4 gN` constant `f` per `TL` kind: `m^2_k = k(k-1) f^2 = (2 f^2, 6 f^2, 12 f^2)` = `1 : 3 : 6` for `k = 2, 3, 4`!), the ratio `m_4 / m_2` is at most `√6 ≈ 2.45` (or `√(238/24) ≈ 3.15`), nowhere near `m_μ/m_e ≈ 206.8` or `m_τ/m_e ≈ 3477`.
   - Also check `T = 0` / space-like signs: for some quarks and neutrinos (`nu`), 2-link and 3-link bodies turn space-like (`m^2 < 0`) while 4-link is time-like (`22`). So `k = 2, 3, 4` gives at most a small `1 : 3 : 6` geometric count, not a fermion mass ladder.
