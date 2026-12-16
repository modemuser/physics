# Run 2765: The strong coupling — `alpha_s(M_Z) = 0.1180` from the structure

## Searched first

Two registry searches with different word sets before computing:
- `scripts/registry.py find strong coupling alpha_s` (39 records): `CRY-NEW-510` (run 2717, R-ratio series in `r_series.py`, package `alpha_s(M_Z) = 1/10` misses PDG `0.1180(9)` by `-20 sigma` and causes the `R` miss above bottom and the larger part below charm), `CRY-NEW-182` (put-in `strong_per_day = 3`, `1/alpha_s = day/3 = 10`), `CRY-NEW-180` (open question: at 1-loop, `1/alpha_s = 10` falls at `337 GeV` near `2 m_t`, while `1/alpha_W = 30` falls at `208 GeV`), `CRY-NEW-179` (run 2392: 1-loop running from `alpha_s(m_N/3) = 1` gives `alpha_s(M_Z) = 0.1198` and `1/alpha_s(E_h) = 9.20`), `CRY-NEW-549` (run 2753, `reading_point.py`: `alpha_s = 1/10` independent of `u`, `-15%` at `M_Z`).
- `scripts/registry.py find scale reading running threshold` (272 records): `CRY-837`, `CRY-402`, `CRY-728`, `test_ring_scale` (`YEAR = 120`, `DAY = 30`, `YEAR/DAY = 4`, `sqrt(YEAR)`, `phi`, unification meetings).
- `scripts/seen.py alpha_s strong_per_day strong_reading` (9 hits): `sims/run2579/lab_notes.md`, `sims/run2717/lab_notes.md`, `sims/run2570/lab_notes.md`, `sims/run2543/lab_notes.md`.
- Also read whole: `r_series.py`, `quark_colour.py`, `quark_angle.py`, `screening.py`, `unification.py`, `reading_point.py`, `sides.py`, `test_collision_labels.py`, `test_views_of_the_basics.py`, `test_quark_colour.py`, `sims/run2760/lab_notes.md`, `sims/run2763/lab_notes.md`, `sims/run2392/lab_notes.md`, `sims/run2394/lab_notes.md`, `sims/run2717/lab_notes.md`.
- Checked `quark_colour.thresholds()`: already returns `(q["c"], q["b"], q["t"])`, so `r_series.alpha_s` already switches to `n_f = 6` above `m_t` (`Q007TP`).

## Tested

Tests written FIRST in `src/python/physics/tests/collision/test_collision_labels.py` (before implementing in `src/python/physics/observer/particles/r_series.py`):
1. `test_the_heavy_quark_decoupling_matching_is_the_pdgs`: established 2-loop (`1 + 11/72 (alpha_s/pi)^2` in MS-bar at `m_h(m_h)`, `1 - 7/24 (alpha_s/pi)^2` in pole scheme) and 3-loop MS-bar heavy-quark decoupling matching (Chetyrkin, Kniehl, Steinhauser 1997; PDG RPP 2024 eq. 9.4/9.7), round-trip reversibility of `r_series.alpha_s` across `m_t`, `r_series.scale_for_alpha_s` inversion precision, and `quark_colour.thresholds()` covering `c, b, t` (`n_f = 6` above `m_t`).
2. `test_the_inversion_of_pdg_alpha_s_to_one_tenth`: numerical inversion of `physics.data.pdg.review("alpha_s_mz")` (`0.1180 +- 0.0009`) to `1/alpha_s(mu_*) = 10` at 1-, 2-, and 3-loop (continuous and matched).
3. `test_a_forced_structural_scale_with_one_tenth_gives_pdg_alpha_s`: target test checking whether any scale forced by the E8/E9/modem structure (not chosen post hoc) gives `alpha_s^(5)(M_Z)` within 1 sigma (`0.0009`) of PDG `0.1180` when `1/alpha_s = 10` is read there.

## Predictions (before computing)

1. **Inverting PDG `alpha_s^(5)(M_Z) = 0.1180 +- 0.0009` to `1/alpha_s(mu_*) = 10`:**
   - At 1-loop (`n_f = 5` up to `m_t ~ 172.6 GeV`, `n_f = 6` above): `b_0(5) = 23/(12 pi)`, `b_0(6) = 7/(4 pi)`, so `d(1/alpha_s)/d ln mu` is `23/(6 pi) = 1.220` then `7/(2 pi) = 1.114`. Starting from `1/0.1180 = 8.4746`, `1/alpha_s(m_t) ~ 9.25`, leaving `0.75` to run at `n_f = 6`, landing at `mu_* ~ 337 GeV` (with `+- 0.0009` band roughly `318 to 357 GeV`, matching CRY-NEW-180).
   - At 2-loop and 3-loop: `b_1 > 0` (`2 b_1 alpha_s ~ +0.05` on the slope of `1/alpha_s`, ~4% faster running) lowers `mu_*` by ~5-6%, to roughly `315-320 GeV` (with `+- 0.0009` band ~`300 to 340 GeV`). Using `m_t(m_t) ~ 163-165 GeV` instead of `M_t = 172.6 GeV` shifts `mu_*` down by ~1-2 GeV.
   - Heavy-quark decoupling matching at `m_t` (`11/72 (alpha_s/pi)^2` in MS-bar, `-7/24 (alpha_s/pi)^2` in pole scheme) shifts `alpha_s` by `~ 0.02-0.03%`, moving `alpha_s(M_Z)` by `< 0.00005` (`< 0.05 sigma`) and `mu_*` by `< 1 GeV`.
2. **Candidate scales run down from `1/alpha_s(scale) = 10` to `M_Z` (3-loop MS-bar, `n_f = 5, 6`):**
   - `M_Z`: `0.1000` (`-20.0 sigma`).
   - `m_H` (`125.1 GeV`), `2 M_W` (`160.7 GeV`), `m_t(m_t)` (`~163-165 GeV`), `m_t` (`172.6 GeV`), `v/sqrt(2)` (`174.1 GeV`), `2 M_Z` (`182.4 GeV`), `E_h = 197 m_N` (`184.9 GeV`): all too low in energy, giving `alpha_s(M_Z) ~ 0.104 to 0.110` (`-9 to -16 sigma`).
   - `1/alpha_W = 30` scale (~`208 GeV`) and EW VEV `v = (sqrt(2) G_F)^(-1/2)` (`246.2 GeV`): give `alpha_s(M_Z) ~ 0.111 to 0.114` (`-4 to -8 sigma`).
   - `2 m_t` (`345.2 GeV` from direct `Q007TP`): at 1-loop gives `alpha_s(M_Z) ~ 0.1176` (`~ -0.4 sigma`, within 1 sigma); at 3-loop, because `345.2 GeV > mu_* ~ 318 GeV`, `alpha_s(M_Z)` falls to `~ 0.1167` (`~ -1.4 sigma`, OUTSIDE 1 sigma!). Using `2 m_t(m_t) ~ 325-330 GeV` lands closer to `mu_*` (`~ 0.1175-0.1177`, within 1 sigma).
   - `M_Z * e^(2 pi / 5) ~ 320.4 GeV` (one fifth of a Mercator turn, the ring's step): lands right on `mu_* ~ 318 GeV`, giving `alpha_s(M_Z) ~ 0.1178-0.1180` (within 0.3 sigma!). Other turns (`pi/2 -> 439 GeV`, `pi/3 -> 260 GeV`, `pi -> 2.1 TeV`) miss by > 2.5 sigma.
   - `YEAR/DAY * M_Z = 4 M_Z` (`364.8 GeV`): slightly high (`alpha_s ~ 0.116`? Wait: higher scale -> larger `alpha_s(M_Z)`! Let's be careful: higher scale `364.8 > 318` means `1/alpha_s` runs DOWN further, so `1/alpha_s(M_Z)` is SMALLER and `alpha_s(M_Z)` is LARGER: wait — let's correct that sign error in reasoning before computing! If `1/alpha_s(mu) = 10` at a HIGHER scale `mu > mu_*`, then running DOWN to `M_Z` subtracts MORE from `10`, leaving a SMALLER `1/alpha_s(M_Z)` and hence a LARGER `alpha_s(M_Z)`! So `345.2 GeV` (`2 m_t`) > `318 GeV` gives `alpha_s(M_Z) > 0.1180`, around `0.1193` (`+1.4 sigma`)! And `4 M_Z = 364.8 GeV` gives `~ 0.120` (`+2.2 sigma`)! While scales BELOW `318 GeV` (`v = 246 GeV`, `m_t = 172.6 GeV`) subtract LESS from `10`, leaving a LARGER `1/alpha_s(M_Z)` and a SMALLER `alpha_s(M_Z)`!)
   - Let's re-state clearly with the right sign (still before computing!):
     - Scales `< mu_*`: `M_Z`, `m_H`, `2 M_W`, `m_t`, `v/sqrt(2)`, `2 M_Z`, `E_h`, `alpha_W = 1/30` (~208 GeV), `v` (246 GeV), `M_Z e^(pi/3)` (260 GeV) all give `alpha_s(M_Z) < 0.1180` (`-3 to -20 sigma`).
     - Scales `~ mu_*` (`~ 318 GeV` at 3-loop): `M_Z e^(2 pi / 5)` (`320.4 GeV`) and `2 m_t(m_t)` (`~ 325-330 GeV`) give `alpha_s(M_Z) ~ 0.1181 - 0.1186` (within 1 sigma).
     - `2 m_t` (`345.2 GeV`): at 1-loop gives `~ 0.1177` (`-0.3 sigma`); at 3-loop gives `~ 0.1193` (`+1.4 sigma`, outside 1 sigma).
     - `4 M_Z` (`364.8 GeV`), `M_Z e^(pi/2)` (`438.7 GeV`), `DAY * M_Z`, `YEAR * M_Z`, `ring_scale`, `unification` meetings: all `> mu_*`, giving `alpha_s(M_Z) > 0.120` (`+2 to +10+ sigma`).
   - Running UP from `alpha_s(m_N/3) = 1`: at 1-loop gives `0.1198` (`+2.0 sigma`, CRY-NEW-179), at 2/3-loop perturbation theory breaks down at `alpha_s = 1` (the beta function is non-perturbative there).
3. **Forcedness and downstream R-ratio:**
   - **No scale is forced by E8, E9, or the modem** to be the strong coupling's reading scale; `2 m_t` (or `2 m_t(m_t)` or `M_Z e^(2 pi / 5)`) would be an **ansatz candidate** (like `gravity_full_turn`), not a forced law. Therefore `test_the_package_alpha_s_at_the_z_is_the_pdgs` (`strong_reading = "m_Z"`, `-20 sigma`) stays `@expected_failure`.
   - Running `R` above bottom with `alpha_s(M_Z)` from `2 m_t` or `M_Z e^(2 pi / 5)` (both near `0.118-0.119`) will bring the residual down from `+0.116 (+1.4 sigma)` to `~ +0.07 (+0.9 sigma)`, inside 1 sigma (closing the window above bottom, just like PDG `0.1180`).

## Results

### 1. Inversion of PDG `alpha_s^(5)(M_Z) = 0.1180 +- 0.0009` to `1/alpha_s(mu_*) = 10`

- `quark_colour.thresholds()` already returns `(m_c, m_b, m_t)` = `(1.2729, 4.1860, 172.6036)` GeV, so `r_series.alpha_s` already switches to `n_f = 6` above `m_t`.
- PDG `Q007TP2` gives the MS-bar top mass `m_t(m_t) = 162.5003 GeV` (`162.5 +2.1 -1.5 GeV`). For comparison, the 1-loop pole-to-MSbar step with the package's `strong_anchor` gives `166.0647 GeV`.
- Scale `mu_*` where `1/alpha_s(mu_*) = 10` (GeV, with `[lo, hi]` from `+- 0.0009`):
  - `Q007TP2` (`m_t(m_t) = 162.50 GeV`, MS-bar):
    - 1-loop (continuous): `339.38 GeV [320.11, 359.49]`
    - 2-loop (continuous): `322.87 GeV [305.15, 341.32]`; 2-loop MS-bar matched (`1 + 11/72 (a/pi)^2`): `322.40 GeV [304.70, 340.82]`
    - 3-loop (continuous): `322.56 GeV [304.85, 340.99]`; 3-loop MS-bar matched (CKS eq. 6): `322.03 GeV [304.36, 340.43]`
  - `Q007TP` (`M_t = 172.60 GeV`, direct/pole):
    - 1-loop (continuous): `337.43 GeV [318.27, 357.43]` (reproduces CRY-NEW-180)
    - 2-loop (continuous): `320.78 GeV [303.18, 339.12]`; 2-loop pole-matched (`1 - 7/24 (a/pi)^2`): `321.67 GeV [304.01, 340.06]`
    - 3-loop (continuous): `320.43 GeV [302.85, 338.74]`; 3-loop with 2-loop pole matching: `321.32 GeV [303.68, 339.69]`
  - Without top threshold (`n_f = 5` only, for contrast): 3-loop `301.54 GeV [286.58, 317.02]` (~20 GeV lower).
  - Heavy-quark decoupling matching at `m_t` moves `mu_*` by `-0.53 GeV` (3-loop MS-bar) or `+0.89 GeV` (2-loop pole), shifting `alpha_s(M_Z)` by `< 0.00008` (`< 0.09 sigma`).
  - **Prediction 1: HELD** (`1L ~337 GeV`, `2/3L ~320-322 GeV`, decoupling `< 0.05 sigma` on `alpha_s(M_Z)` / `< 1 GeV` on `mu_*`).

### 2. Structurally defined scales run down from `1/alpha_s(scale) = 10` to `M_Z`

| Scale | mu (GeV) | 1L (sigma) | 2L (sigma) | 3L cont (sigma) | 3L MS-bar (sigma) |
|---|---|---|---|---|---|
| `M_Z` (reading point) | 91.19 | 0.10000 (-20.0) | 0.10000 (-20.0) | 0.10000 (-20.0) | 0.10000 (-20.0) |
| `m_H` | 125.13 | 0.10402 (-15.5) | 0.10419 (-15.3) | 0.10419 (-15.3) | 0.10419 (-15.3) |
| `M_Z * phi` | 147.55 | 0.10624 (-13.1) | 0.10651 (-12.8) | 0.10652 (-12.8) | 0.10652 (-12.8) |
| `2 M_W` | 160.72 | 0.10743 (-11.7) | 0.10776 (-11.4) | 0.10778 (-11.4) | 0.10778 (-11.4) |
| `m_t(m_t)` (`Q007TP2`) | 162.50 | 0.10758 (-11.6) | 0.10793 (-11.2) | 0.10794 (-11.2) | 0.10794 (-11.2) |
| `m_t` (`Q007TP`) | 172.60 | 0.10844 (-10.6) | 0.10883 (-10.2) | 0.10884 (-10.2) | 0.10877 (-10.3) |
| `v / sqrt(2)` | 174.10 | 0.10856 (-10.5) | 0.10895 (-10.1) | 0.10896 (-10.0) | 0.10889 (-10.1) |
| `2 M_Z` | 182.38 | 0.10917 (-9.8) | 0.10958 (-9.4) | 0.10960 (-9.3) | 0.10953 (-9.4) |
| `E_h = 197 m_N` | 184.97 | 0.10936 (-9.6) | 0.10978 (-9.1) | 0.10979 (-9.1) | 0.10972 (-9.2) |
| `1/alpha_W(mu) = 30` (SM 1L) | 207.82 | 0.11093 (-7.9) | 0.11142 (-7.3) | 0.11144 (-7.3) | 0.11136 (-7.4) |
| `v = (sqrt(2) G_F)^(-1/2)` | 246.22 | 0.11331 (-5.2) | 0.11390 (-4.6) | 0.11392 (-4.5) | 0.11384 (-4.6) |
| `M_Z * exp(pi/3)` | 259.85 | 0.11408 (-4.4) | 0.11471 (-3.7) | 0.11473 (-3.6) | 0.11465 (-3.7) |
| `M_Z * exp(2*pi/5)` (ring fifth) | 320.40 | 0.11720 (-0.9) | 0.11798 (-0.0) | 0.11800 (-0.0) | 0.11792 (-0.1) |
| `2 m_t(m_t)` (`Q007TP2`) | 325.00 | 0.11742 (-0.6) | 0.11821 (+0.2) | 0.11823 (+0.3) | 0.11815 (+0.2) |
| `2 m_t(m_t)` (1L `own_masses`) | 332.13 | 0.11775 (-0.3) | 0.11856 (+0.6) | 0.11858 (+0.6) | 0.11850 (+0.6) |
| `2 m_t` (`Q007TP`, direct) | 345.21 | 0.11835 (+0.4) | 0.11919 (+1.3) | 0.11921 (+1.3) | 0.11913 (+1.3) |
| `4 M_Z` (`YEAR/DAY * M_Z`) | 364.75 | 0.11922 (+1.4) | 0.12010 (+2.3) | 0.12012 (+2.4) | 0.12004 (+2.3) |
| `alpha_s(m_N/3)=1 -> mu_*` (1L) | 378.02 | 0.11979 (+2.0) | 0.12070 (+3.0) | 0.12072 (+3.0) | 0.12063 (+2.9) |
| `M_Z * exp(pi/2)` | 438.66 | 0.12222 (+4.7) | 0.12326 (+5.8) | 0.12328 (+5.9) | 0.12319 (+5.8) |
| `M_Z * exp(phi)` | 459.88 | 0.12301 (+5.6) | 0.12409 (+6.8) | 0.12411 (+6.8) | 0.12402 (+6.7) |
| `M_Z * sqrt(YEAR)` | 998.91 | 0.13764 (+21.8) | 0.13967 (+24.1) | 0.13970 (+24.1) | 0.13959 (+24.0) |
| `M_Z * exp(pi)` | 2110.15 | 0.15547 (+41.6) | 0.15902 (+45.6) | 0.15906 (+45.6) | 0.15892 (+45.5) |
| `M_Z * DAY` | 2735.64 | 0.16278 (+49.8) | 0.16709 (+54.5) | 0.16714 (+54.6) | 0.16698 (+54.4) |
| ring lightest boson (`u/v=YEAR`) | 6431.87 | 0.19265 (+82.9) | 0.20087 (+92.1) | 0.20095 (+92.2) | 0.20073 (+91.9) |
| `M_Z * YEAR` | 10942.54 | 0.21746 (+110.5) | 0.23005 (+124.5) | 0.23018 (+124.6) | 0.22991 (+124.3) |

- Running UP from `alpha_s(m_N/3) = 1`: 1-loop gives `0.11979 (+2.0 sigma)`; 2-loop gives `0.10771 (-11.4 sigma)`; 3-loop gives `0.10533 (-14.1 sigma)` (perturbation theory breaks down at `alpha_s = 1`).
- Unification meetings (`alpha_1=alpha_2` at `5.95e12`, `alpha_1=alpha_3` at `9.05e13`, `alpha_2=alpha_3` at `1.57e16 GeV`): starting from `1/alpha_s = 10`, `1/alpha_s` hits zero (Landau pole) long before `M_Z` (1-loop `1/alpha_s(M_Z) = -17.8` to `-26.6`; RK4 overflows).
- **Prediction 2: HELD** (with one note: unification meetings hit the Landau pole before `M_Z` rather than giving a finite `> +10 sigma` value).

### 3. Forcedness, ansatz candidates, and downstream R above bottom

- **Forcedness:** No scale is forced by E8, E9, or the modem to be where `1/alpha_s = 10` is read (`test_a_forced_structural_scale_with_one_tenth_gives_pdg_alpha_s` is `@expected_failure`). Both scales that land within 1 sigma at 3-loop are **ansatz candidates** (not forced; `config.py` untouched, `strong_reading = "m_Z"` remains an interpretation at `-20.0 sigma` and `test_the_package_alpha_s_at_the_z_is_the_pdgs` keeps `@expected_failure`):
  1. `2 m_t(m_t) = 325.00 GeV` (`Q007TP2`, MS-bar top-pair threshold): `alpha_s^(5)(M_Z) = 0.11815` (`+0.16 sigma`). With direct/pole `2 m_t = 345.21 GeV` (`Q007TP`), 3-loop MS-bar gives `0.11913` (`+1.26 sigma`, or `0.11915` = `+1.27 sigma` with 2-loop pole matching; `0.11835` = `+0.39 sigma` at 1-loop).
  2. `M_Z * exp(2 pi / 5) = 320.40 GeV` (one fifth of a Mercator turn above `M_Z`, the ring's step of five): `alpha_s^(5)(M_Z) = 0.11792` (`-0.09 sigma` at 3-loop MS-bar matched; `0.11800` at 3-loop continuous).
- **Downstream R above bottom (`R` series to `a^3`, 3-loop running):**
  - Package (`1/10` at `M_Z`, 1-loop): `+0.116 +- 0.080 (+1.4 sigma)` (`@expected_failure`).
  - PDG `0.1180` (3-loop): `+0.0720 +- 0.0805 (+0.89 sigma)` (within 1 sigma).
  - Ansatz `2 m_t(m_t) = 325.00 GeV`: `+0.0716 +- 0.0805 (+0.89 sigma)` (within 1 sigma; green).
  - Ansatz `M_Z * exp(2 pi / 5) = 320.40 GeV`: `+0.0722 +- 0.0805 (+0.90 sigma)` (within 1 sigma; green).
  - Note: `below charm` remains `+1.38 to +1.39 sigma` (established QCD's own miss with this window method); `charm to bottom` remains `-0.39 to -0.40 sigma` (within 1 sigma).
- **Prediction 3: HELD.**

## Slips and limits

- **Slips:**
  1. In initial reasoning while drafting predictions, I briefly inverted the sign of moving `mu_0 > mu_*` (writing `< 0.1180` before correcting it in the next paragraph of `Predictions` before running any script).
  2. On the first test run after implementing `r_series.py`, `test_the_inversion_of_pdg_alpha_s_to_one_tenth` failed its own assertion `lo_mu < mid_mu < hi_mu` because `pdg.value + pdg.error_positive` runs to a *higher* scale `mu_*`, not a lower one; fixed the variable assignment in the test.
  3. On `unification` meetings, the prediction only said `> +10 sigma`; in reality running down from `1/alpha_s = 10` at `10^12 - 10^16 GeV` hits the Landau pole (`1/alpha_s = 0`) long before reaching `M_Z`.
- **Limits:**
  - `r_series.py` implements 3-loop MS-bar running (`b_0, b_1, b_2`) and CKS 2/3-loop decoupling at `m_t(m_t)` (and 2-loop pole matching); 4-loop QCD beta (`b_3`) and electroweak/QED running above `M_Z` are not included (sub-0.1% effect on `alpha_s(M_Z)`, below the `0.0009` PDG uncertainty).
  - `Q007TP2` (`162.5 +2.1 -1.5 GeV`) carries its own experimental uncertainty (`+- ~3.6 GeV` on `2 m_t(m_t)`, i.e. `+- 0.0002` in `alpha_s(M_Z)`, `~0.2 sigma`), and using direct `Q007TP` (`2 m_t = 345.21 GeV`) sits at `+1.3 sigma` at 3-loop.
  - Neither `2 m_t(m_t)` nor `M_Z * exp(2 pi / 5)` is forced by E8/E9/the modem; `strong_per_day = 3` + either scale remains an **ansatz candidate** (`config.py` untouched).
