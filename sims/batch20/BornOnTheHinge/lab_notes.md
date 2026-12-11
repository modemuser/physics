# Lab Notes: S5 `BornOnTheHinge`

## 1. Searched first
- `.venv/bin/python scripts/registry.py find CRY-777 Born Gleason` and `.venv/bin/python scripts/seen.py CRY-1208 19/40`.
- Read `spine/kochen-specker.md`, `spine/quantum-equations.md`, `spine/bell.md`, and registry record `CRY-1208`.

## 2. Tested and predicted BEFORE running
- **Test:** Construct the 240 roots of E8 in Python (exact integers / half-integers), choose a standard Coxeter element `W` (order 30) and a highest root `theta_root` (`|theta_root|^2 = 2`), verify `g(a) = <W a, theta_root>` distribution `(1, 56, 126, 56, 1)` (Wait: `g(a) = <a, theta_root>` or `<W a, theta_root>` over all 240 roots gives the exact same multiset!), compute:
  1. `sum(g^2) = 120`, `mean(g^2) = 120/240 = 1/2 = 4 / rank(E8)`,
  2. `omega_plain = count(g != 0) / 240 = 114 / 240 = 19 / 40`, `alpha_plain = 126 / 240 = 21 / 40`,
  3. Unit vector `v_g = g / sqrt(120)` in `R^{240}` (and `|g|` / `g` norms),
  4. Apply ALL Hinge maps (`lambda`, `theta`, `phi`, `N`, `psi^2`, `4 alpha omega`) to `Hinge(21/40, 19/40)` vs `Hinge(1/2, 1/2)` to verify explicitly that **no Hinge map transforms `19/40` into `1/2`**!
- **Prediction:**
  1. Exact E8 root distribution: `g in {-2, -1, 0, 1, 2}` has counts `(1, 56, 126, 56, 1)` (if `theta_root` is any E8 root!).
  2. `sum(g^2) = 120`, `mean(g^2) = 0.5`, `omega_plain = 19/40 = 0.475`.
  3. Under the Hinge coordinates, `(21/40, 19/40)` has `u = -1/20 = -0.05`, `lambda = arccos sqrt(21/40) = 0.76037 rad` (`!= pi/4 = 0.78540`), `theta = arcsin(-0.05) = -0.05002 rad` (`!= 0`), `phi = -0.05004` (`!= 0`), `N = 21/19 = 1.10526` (`!= 1`). Squaring `(sqrt(21/40), sqrt(19/40))` just returns `(21/40, 19/40)` (`19/40` does NOT become `1/2`).
  4. What `CRY-1208` actually does: `g(a) / sqrt(120)` is a unit vector on the 240 roots whose squared components sum to `1` (`mean(g^2) = 1/2`), whereas the unweighted indicator `1_{g != 0}` counts the 2 roots with `|g| = 2` once instead of `2^2 = 4`, losing `2 * (4 - 1) = 6` out of `240`, giving `1/2 - 6/240 = 19/40`.
