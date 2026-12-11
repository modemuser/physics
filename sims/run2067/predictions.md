# Run 2067 Pre-Run Predictions

**Date:** 2026-12-06  
**Folder:** `<local-path>`  
**Written BEFORE creating or running `run.py`.**

## Searched First
1. `.venv/bin/python scripts/registry.py find E18 Coxeter wave lifted reflection` -> 18 records (`CRY-663`, `CRY-1766`, etc.).
2. `.venv/bin/python scripts/seen.py lifted reflection 4X 5=3+2` -> 3 hits (`CRY-1746`, `sims/run1837/lab_notes.md`).
3. `.venv/bin/python scripts/registry.py find k_- 1+lam18 generation movers` -> 25 records (`CRY-253`, `CRY-1760`, `CRY-1761`, `CRY-1766`, `CRY-1776` / `run2012`, etc.).
4. `.venv/bin/python scripts/seen.py E18 k_- phase 3/5 2/5` -> 0 hits.
5. Inspected `SPINE-INDEX.md`, `notes/mass-identity-synthesis.md` (Sections 2 & 5), `CRY-1632`, `CRY-1704`, `CRY-1746`, `CRY-1761`, and `sims/run2062/`, `sims/run2061/`, `sims/run2060/`, `sims/run2057/`.

## Predictions (Closed Pre-Run)

### Question 1: Exact Mechanism of `E_{18}`'s `1 + \lambda_{18}`, Canonical Norm, & `P_{cp}` (`d^c`)
- **P1a (Algebraic origin of `1 + \lambda_{18}`):** Since `(L_1 - L_3)/(L_2 - L_3) = 1 + (L_1 - L_2)/(L_2 - L_3) = 1 + \lambda_{18}` on `k_-` (and `1 + \lambda_{18}^{-1}` on `k_+`), we predict `k_-(\chi_1 - \chi_2) / k_-(\chi_2 - \chi_3) = \lambda_{18}` (up to sign), arising because in `std_ord(18)` (`(4,2,3,5,1,6..18)`) the Coxeter element `T_{18}` (or `T_{18}^{-1}`, or a short simple-reflection relation in `T_{18}`) maps the mover `\chi_2 - \chi_3` to `\chi_1 - \chi_2` (modulo the kernel of `C_{18} v_p`, i.e., `E_9..E_{18}` tail or orthogonal complement). We predict this fails in `fg_ord(18)` and `rev_ord(18)` because changing the `E_8` reflection order breaks the mover mapping under `T_{18}`. We predict it holds identically in old-label `copy = 1, 2, 3` (`old_u`, `old_ec`) via `g_N` transport of `P_c`.
- **P1b (Canonical norm of `k_-` and `c`):** Under `||k_-||` or `<v_p, C_{18} v_m> = 1`, `c * (L_2 - L_3) = \ln(M_2) \approx 3.052`, which is `~11.12 \ln(\lambda_{18})`. We do NOT know in advance whether `c` under a canonical norm (`||k_-||_2 = 1`, `||k_-||_{C_8^{-1}} = 1`, or `<v_p, C_{18} v_m> = 1`) lands on a simple rational multiple of `\ln(\lambda_{18})` or `\pi`; we will measure all canonical norms directly.
- **P1c (`P_{cp}` / `d^c` action of `k_-(E_{18})`):** Because `k_-` is linear on roots and `d^c` sits on `P_{cp} = [(1,2), (1,3), (2,3)]`, the three place values `(L_{(1,2)}, L_{(1,3)}, L_{(2,3)})` must be **monotonic** in `{1,2}, {1,3}, {2,3}` with step ratio `(L_1 - L_3)/(L_1 - L_2) = 1 + \lambda_{18}^{-1}`. Since `s_{d^c} = (c_{25}, 1/B, B) \approx (0.5355, 0.0991, 10.09)` is non-monotonic in `P_{cp}` (`(1,2)` lies between `(1,3)` and `(2,3)`), we predict `exp(-c_d * k_-(E_{18}))` in natural `P_{cp}` order CANNOT reproduce `s_{d^c}`, and even sorted `(1/B, c_{25}, B)` has log-ratio `|\ln(c_{25} B)/\ln(B^2)| \approx 0.365` vs `1/(1 + \lambda_{18}) = 0.432`, so we predict `exp(-c_d * k_-(E_{18}))` fails `SIGMA17_PDG` (`\chi^2 > 1000`).

### Question 2: `5 = 3 + 2` Lifted-Mirror Phase Hypothesis (`CRY-1632` / `CRY-1704`)
- **P2a (1-angle law `(a_u, a_d, a_l) = (-1, +3/5, +2/5) * \Phi_{4X}`):**
  - Fixed `\Phi_{4X} = \pi/2` gives `(-1/2, +3/10, +1/5)\pi`; we predict `\chi^2 \approx 173` (matching `run2060` when scales are at `5p_A`, and somewhat lower if `[M_2, \xi_u, c_{25}]` re-fit).
  - Clean shifts `\Phi_{4X} = \pi/2 + \theta` (`\theta \in \{1/\xi_u, 1/24, \pi/24, \arctan(1/M_2), \arctan(1/\xi_u)\}`): since `\pi/2 + \pi/24 = (25/48)\pi` matches `a_u/\pi = -0.52073` to `0.0001\pi` while shifting `a_d, a_l` to `(5/16, 5/24)\pi = (+0.3125, +0.2083)\pi` (`~3\sigma` off `5p_A`'s `(+0.3030, +0.2177)\pi`), we predict `\Phi_{4X} = \pi/2 + \theta` and the 1-angle fit `\Phi_{4X}` will drop `\chi^2` from `173` to `~15\text{--}35` (improving strongly over `\pi/2`, yet still visibly penalized on `a_d, a_l` relative to `5p_A`'s `\chi^2 = 2.71`).
- **P2b (Direct `n_{4X}` matrix lift replacement on `{4, X}` in `U_5, D_5, L_5`):**
  - Because `n_{4X}` is a real orthogonal `240\times 240` signed permutation matrix with `n_{4X}^2 = -1` on `{4, X}` (eigenvalues `+i, -i`) and `+1` on `{1,2,3}` and `P_0 = {4,X}`, directly inserting `n_{4X}` (without choosing a single `+i` or `-i` eigen-sector or scalar phase) cannot mimic a single scalar `e^{i a_f}`. We predict direct real `n_{4X}` insertion gives `\chi^2 \gg 100` (failing to reach `5p_A`), and we do not know in advance whether projecting onto `+i`/`-i` sectors or taking fractional powers `n_{4X}^{p_f}` (`p_u = -1, p_d = +3/5, p_l = +2/5`) improves or degrades `\chi^2`.
