# D1 Lab Notes

Script: `sims/batch29/D1/run.py` -> `sims/batch29/D1/out.txt` (exact integer/Fraction arithmetic on `src/python/physics/` + `sims/run1926/pdg/*.json` as guide only).

Prediction check:
- Prediction 1 & 2 (`M1-B1b/B9`, `M1-B1a`, and `M2-A6b` on `C1` `{1,2,3}` and `C2` `OLD 1,2,3`): **Held, with one structural surprise in `M2-A6b` `u` and `d`.**
  - `M1-B1b` (4 links): `(432,432,432; 192,192,192; 48,48,48)` (`1:1:1`, `u/d=2`, `e/d=3`).
  - `M1-B9` (2,3,4 links): `(72,216,432; 32,96,192; 8,24,48)` (`1 : sqrt(3) : sqrt(6) ≈ 1 : 1.732 : 2.449`, vs PDG guide ratios `e:μ:τ ≈ 1:206.768:3477.37`, `u:c:t ≈ 1:589.306:79909.1`, `d:s:b ≈ 1:19.766:890.638`, `u/d ≈ 0.4596`, `c/s ≈ 13.70`, `t/b ≈ 41.23`).
  - `M1-B1a` (`OL` `C_4` on `C2`): copies `1,2,3` are degenerate `(238, 238, 238)` for `e`, `(142, 142, 142)` for `e^c`, while quarks split across the three colours (`u^c: -2,22,142`; `u: -2,70,238`; `d,d^c: -2,22,70`), identical across copies `1..3`.
  - `M2-A6b` (`t_h^{exact}`): on `C1`, `e` gives `(10, 8, 7)` (`1,2,3`), whereas `d` splits all three quark colours into 3-tuples (`'1': [8,28,48]`, `'2': [32,52,72]`, `'3': [7,44,64]`) because `W^t` rotates colour mod 3 from `t=0`, and `u` has no `h={4,X}` join on `{1,2,3}` (its `{1,2,3}` pairs take values `[7..21]` over pairs, while `{4,X}` joins `4, X`). On `C2` (`OLD` `1..3`), `e` joins cross-copies (`(1,2):8, (1,3):7, ...`) and `u, d` scatter by copy pair and colour.
