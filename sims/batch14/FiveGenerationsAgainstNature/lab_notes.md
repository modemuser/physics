# Run B14: FiveGenerationsAgainstNature

## Search Before Compute
Ran both required searches prior to writing or running `run.py` (logged in `steps/846` & `steps/847`):
1. `.venv/bin/python scripts/registry.py find "five generations" "asymptotic freedom"` (`steps/846`):
   - Found **`CRY-1111`** (`run 1868`: tick-invariant chiral anomaly-free content in `E_8` is `5` generations of `15` + `5` extra `5bar`s, or its conjugate), `CRY-155` / `CRY-436` (`b_0 = 11 - 4 N_gen / 3 = 7 > 0` for `N_gen = 3`, requiring `n_f < 33/2` i.e. `N_gen < 8.25` for asymptotic freedom!), `CRY-152`.
2. `.venv/bin/python scripts/seen.py "N_nu" "Z width" "PDG"` (`steps/847`):
   - Found **`notes/HOLLOW-DIAMONDS.md` line 334**, quoting the local PDG `2024` / `RPP 2024` value already recorded in this repository:
     `N_nu = 2.9963 +- 0.0074` (from invisible `Z` width!).

## Pre-Registered Target List (Observables Selected BEFORE Looking Up Remaining Numbers)
Notice `QUEUE.md` specifies: *"This is a target list, not a comparison of the model with data... candidates listed before any number is looked up; from the Particle Data Group's service where a number is needed, else 'from memory'"*:
1. **Z boson invisible decay width (`Gamma_inv` / `N_nu`):**
   - Light left-handed neutrinos (`m_nu < m_Z / 2 ~ 45.6 GeV`) couple universally to `Z^0`. Local repository PDG record (`notes/HOLLOW-DIAMONDS.md` line 334): `N_nu = 2.9963 +- 0.0074`. Any `N_gen = 5` light neutrinos gives `N_nu = 5` (excluded at `> 270 sigma` unless `m_{nu_4, nu_5} > m_Z / 2 ~ 45 GeV`, already excluding naive light 4th/5th generations).
2. **Running of the strong coupling `alpha_s(mu)` & asymptotic freedom (`beta_3`):**
   - Using standard 1-loop QCD `SU(3)_c` beta coefficient `b_0 = 11 - (2/3) n_f` (known/textbook; also in `Physics/Physics/StrongForce` / `WeinbergAngle`):
     - Each SM generation adds `1` `Q` `(3,2)` (`2` Dirac-equivalent Weyl triplets) + `1` `u^c` + `1` `d^c` = `2` Dirac quark flavors (`Delta n_f = 2`, `Delta b_0 = -4/3`, or Weyl contribution `sum T(R) = 2 * (1/2) + 1/2 + 1/2 = 2`, `(2/3)*2 = 4/3`).
     - Each extra `5bar = (d^c, L)` adds `1` Weyl `3bar` (`d^c`), i.e. `Delta n_f = 1/2` (`Delta b_0 = -1/3`).
     - Total for `5` generations + `5` extra `5bar`s (plus their conjugates if vector-like!):
       * Chiral-only `5` gens (`n_f = 10` light quarks) + `5` `5bar`s (`+2.5` Dirac flavors -> `n_f^{eff} = 12.5`): `b_0 = 11 - (2/3)(12.5) = 11 - 25/3 = +8/3` (still asymptotically free at 1-loop IF the extra `5` `5bar`s have no `5` mirror partners!).
       * If the `5` extra `5bar`s pair as `5` vector-like `5 + 5bar` multiplets (`5` full Dirac `d`-type quarks, `+5` Dirac flavors -> `n_f = 10 + 5 = 15`): `b_0 = 11 - (2/3)(15) = +1` (barely asymptotically free!).
       * Measured running `alpha_s(M_Z) = 0.1180 +- 0.0009` (known/PDG) from `Q ~ 1 GeV` to `TeV` scales restricts colored Weyl flavors well below `n_f = 15` below the TeV scale (`Delta b_0` would flatten `alpha_s` running dramatically and conflict with DIS/jet/event-shape determinations, plus electroweak precision `S, T` parameters & Higgs `gg -> H -> gamma gamma` loop exclusion of sequential chiral 4th/5th quarks!).
3. **Direct collider searches (LEP-2 & LHC Run 2, marked `(known/PDG)` unless verified locally):**
   - LEP-2 pair production of sequential heavy charged leptons `L^+ L^-` and stable/decaying heavy neutrinos `nu_4`: lower limits `~ 100 GeV` (`m_{L^+-} > 100.8 GeV`, `m_{nu_4} > 90.3 / 80.5 GeV` (known/PDG)).
   - LHC direct searches for vector-like quarks (`T, B`, i.e. extra `d`-type `5 + 5bar` quarks) and 4th-generation chiral quarks: `m_{VLQ} >~ 1.3 - 1.5 TeV` (`(known/PDG)`), and sequential chiral 4th-generation quarks excluded across essentially the entire perturbative mass range up to unitarity limits (`> 600-800 GeV` and ruled out by `125 GeV` Higgs `sigma(gg -> H)` enhancement by `~9x`!).
   - Extra `Z'`, leptoquarks (`X`), and dark/vector-like leptons (`L` in extra `5bar`s): LHC direct `L^+ L^-` / vector-like lepton bounds (`m >~ 100 - 1000 GeV` depending on mixing/decay channel `(known/PDG)`).

Let's write a small reproducible Python check script `sims/batch14/FiveGenerationsAgainstNature/run.py` to compute the exact 1-loop and 2-loop `SU(3) x SU(2) x U(1)` beta-function coefficients `(b_1, b_2, b_3)`, Landau-pole scales, and `N_nu` / `S` parameter sensitivity across `N_gen in {3, 4, 5}` + `{0, 5 chiral, 5 VL}` extra `5bar`s, alongside the exact PDG `2024` `N_nu` bound from `notes/HOLLOW-DIAMONDS.md` L334!
