# B11 SharesOnTheNine — Lab Notes

## Searched first
1. `.venv/bin/python scripts/registry.py find shares nine koide sqrt2` -> `CRY-674` (helix `P~ = t_theta P`, shares `1/3` and `2/3` per round on node 6, `2/9` observer tick; Koide needs `|b|/a = 1/sqrt(2)`).
2. `.venv/bin/python scripts/seen.py shares nine tick gain sixteen ninths` -> `CRY-648` (`run 1674`: circulant `(a, delta) = (0, pi/2)` gives `Q = 1/2`, Koide requires `|b|/a = 1/sqrt(2)` and symmetric hop), `CRY-981` (`run 1829`), `BOT-276`.

## Question
Does the tick's gain on `E_12` across the 9-rings (`H_12`, period `18`, cyclic `[E8:eps_1..5, L:eps_6..9]`) and the three 3-rings inside the 9 (`{j, j+3, j+6 mod 9}`) produce Koide's amplitude ratio `N = 1/2` (`b/a = 1/sqrt(2)` in `sqrt(m_k) = mu (1 + sqrt(2) cos(...))`) or the share ratio `16/9` (`4/3` or `(4/3)^2`) out of lattice/tick shares, in Reading A and Reading B, or must `N = 1/2` (`sqrt(2)`) be put in?

## Predictions (written BEFORE running)
- **P1 (Ring of 9 shares):** On the cyclic 9-ring `[eps_1..eps_5, eps_6..eps_9]` (`H_12` shifts `-1 mod 9`), the three 3-step cosets `{j, j+3, j+6}` have `(E8, link)` splits `2+1, 2+1, 1+2` (two E8 + one link, and one E8 + two links). So the E8 share per 3-coset is `{2/3, 2/3, 1/3}` (average `5/9`, link share `4/9`), NOT `1/2`!
- **P2 (E12 tick gain `C8o` / `H_12` shares across 240 roots & `W`-rings):** Computing the `E12` tick gain (`C8o` or `H_12` nonzero-link share `nz_link / 18` and signed gain `(v . C_12 . theta)` / link norm along the `H_12` orbit of period 18, and restricting to the 3-step coset `t mod 3`!) across all 240 E8 roots (Reading A places/doublets and Reading B copies):
  - Shares along `H_12` (`E8` vs `link`, and `|link|^2` shares) will give rational multiples of `1/9` and `1/18` (e.g., `4/9`, `5/9`, `10/18`, and sums/products like `(5/9)*(4/9) = 20/81` or `(4/3)^2 = 16/9` from `|eps_i|^2` / Schur norm?), NOT `N = 1/2` (`|b/a| = 1/sqrt(2)` in the Koide circulant) without tuning! Wait: let's check EVERY exact share, second moment `(b/a)^2`, and variance across 9-rings and 3-rings inside 9 to see whether `1/2` or `16/9` ever emerges naturally!
- **P3 (Where `16/9` vs `1/2` actually sits):** On the 9-ring Schur complement / `eps` Gram matrix (`<eps_a, eps_b> = delta_ab - 1/9`), `sum` of variances or `(4/3)^2 = 16/9` (4 links out of 3? Or `sum_{links} = 4/3` squared, or `(4/9) * 4 = 16/9`, or `tr(G_L) = 4 - 4/9 = 32/9`) might appear naturally as a combinatorial count on the 4 links vs 9 modes, whereas `N = 1/2` (`sqrt(2)`) requires `Var / Mean^2 = 1` (i.e. `b^2 / a^2 = 1/2`, or `|b|/a = 1/sqrt(2)`) which we predict does NOT equal the gain share variance/mean^2 on `E12` (so `N = 1/2` is put in or from `Q = 2/3` / tight-binding circulant normalization)!
