# Batch 4, Part H: The mixing slope (`MixingSlope`)

Exploration (the working rules, "Exploring"; rules of `notes/batch3/the reviewer-PROMPT.md` "The one danger tonight: numerology").
Folder `sims/batch4/MixingSlope/` and note `notes/batch4/MixingSlope.md` checked free with `ls` before creation.
No Lean / lake runs; no edits outside `sims/batch4/MixingSlope/` and `notes/batch4/MixingSlope.md`; no network.

## Searched first

1. `.venv/bin/python scripts/registry.py find mixing slope gluon`: 9 records (`CRY-851`, `MAT-110`, `CRY-849`, `CRY-848`, `CRY-850`, `CRY-846`, `CRY-847`, `CRY-842`, `CRY-845`).
2. `.venv/bin/python scripts/registry.py find Euler Maclaurin leptoquark`: `CRY-850`, `CRY-849`, `CRY-842`, `CRY-846`, `CRY-851`, `CRY-847`, `CRY-848`, `CRY-860`, plus earlier records.
3. `.venv/bin/python scripts/seen.py mixing slope gluon`: `CRY-849`, `CRY-851`, `CRY-860`, `sims/run1785/lab_notes.md`, `sims/run1788/lab_notes.md`, `sims/run1793/lab_notes.md`, `notes/BOXES.md`, `notes/lab_notes.md`, `registry/results/crystal.jsonl`.
4. `.venv/bin/python scripts/seen.py Euler Maclaurin leptoquark`: `sims/run1786/lab_notes.md`, `TopDown/Statics/Green/GreenSlopeLazy.lean`, `sims/run1772/lab_notes.md`, `notes/lab_notes.md`.
5. Read in full: `notes/batch4/QUEUE.md` (Part H), `notes/batch3/the reviewer-PROMPT.md`, `notes/literature/pdg-ckm-2026.md`, `CRY-841..851`, `CRY-860`, `sims/run1782/lib.py`, `sims/run1783/lib83.py`, `sims/run1784/lib84.py`, `sims/run1785/*`, `sims/run1786/r3_r6_spread.py`, `r7_beyond.py`, `lab_notes.md`, `sims/run1787/*`, `sims/run1793/partB.py`, `partB_fix.py`, `lab_notes.md`.

## Conventions and constants

- Tick angle: $\tau = 2\pi/30 = \pi/15$, $z = e^{i\tau}$.
- Euler-Maclaurin factor: $\mathrm{EM}(\tau) = \frac{i\tau}{1 - e^{-i\tau}} = \frac{\tau/2}{\sin(\tau/2)} e^{i\tau/2}$.
- One-tick mean phase: $\langle e^{-i\tau u}\rangle_{u\in[0,1]} = \frac{1 - e^{-i\tau}}{i\tau} = \mathrm{EM}(\tau)^{-1} = \mathrm{sinc}(\pi/30)\,e^{-i\pi/30}$.
- Chord-over-arc slope:
  $$c_a = \frac{1 - e^{-i\tau}}{\tau\sqrt{12}} = \frac{i}{\sqrt{12}}\langle e^{-i\tau u}\rangle = \frac{i/\sqrt{12}}{\mathrm{EM}(\tau)} = \frac{\sin(\pi/30)}{(\pi/30)\sqrt{12}}\,e^{i(\pi/2 - \pi/30)} \approx 0.0301197 + 0.2865694\,i.$$
- Prior baseline leads (not new candidates): $c_0 = \frac{i}{\sqrt{12}} e^{-i\pi/30}$ (CRY-849), $c_b = \frac{i}{\sqrt{12}}\overline{\mathrm{EM}(\tau)}$ (run 1786/1793), $c_{\text{cov}} = -\frac{1}{\sigma_A}\mathrm{Cov}(u, e^{-i\tau u})$ (run 1786).
- Frames a day on the triangle sides `(12), (13), (23)`: $F_u = (1, 0, -1)$, $F_d = (3, 2, 1)$.
- Target CKM (PDG 2026, `notes/literature/pdg-ckm-2026.md`):
  $|V_{us}| = 0.22517(68)$, $|V_{cb}| = 0.04189^{+0.00081}_{-0.00069}$, $|V_{ub}| = 0.003763^{+0.000088}_{-0.000083}$, $|J| = (3.16^{+0.13}_{-0.11})\times 10^{-5}$, $\delta = 1.154(25)$ rad.
- Target PMNS (from memory / queue H2, to be checked):
  $\sin^2\theta_{12} = 0.307$, $\sin^2\theta_{23} = 0.546$, $\sin^2\theta_{13} = 0.0220$.
- Scorer note: we will score EVERY candidate TWO ways:
  1. **Exact fixed-mass CKM scoring**: solve `(s_u, delta_u)` and `(s_d, delta_d)` from `sector_solutions` so the 4 quark mass ratios `(m_u/m_t, m_c/m_t, m_d/m_b, m_s/m_b)` are held EXACTLY at `MQ`, and score the 5 CKM observables (`|V_us|, |V_cb|, |V_ub|, |J|, delta`) against PDG 2026 (with asymmetric log errors as in `lib84.py` and linear/PDG sigma).
  2. **`lib84.py` mode `P` (polished)**: `least_squares` polishing `(s_u, delta_u, s_d, delta_d)` over the 9 residuals (`SIGQ` mass tolerances + 5 PDG 2026 CKM residuals), reporting any difference from exact fixed-mass scoring and any polishing tolerance sensitivity.

---

## Pre-registered Candidates for H1 (written BEFORE any scoring code)

Count: **19** new/systematic H1 candidates (plus 3 prior references from runs 1785-1786). All exact functions $h(F)$ are evaluated directly at $F \in F_u, F_d$ (NOT linearised before scoring).

### Group 1: Plain phase sums and integrals over ticks/frames
1. `H1_01_mean_smooth`: $h(F) = \langle e^{-i\tau F u}\rangle_{u\in[0,1]} = \frac{1 - e^{-i\tau F}}{i\tau F}$. Linear coeff: $-i\tau/2$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
2. `H1_02_mean_smooth_conj`: $h(F) = \langle e^{+i\tau F u}\rangle = \frac{e^{i\tau F} - 1}{i\tau F}$. Linear coeff: $+i\tau/2$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
3. `H1_03_indep_smooth`: $h(F) = \langle e^{-i\tau u}\rangle^F = \left(\frac{1 - e^{-i\tau}}{i\tau}\right)^F$. Linear coeff: $\ln\mathrm{sinc}(\pi/30) - i\pi/30$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
4. `H1_04_sum30_left`: $h(F) = \frac{1}{30}\sum_{n=0}^{29} e^{-i\tau F n / 30} = \frac{1}{30}\frac{1 - e^{-i\tau F}}{1 - e^{-i\tau F/30}}$ (limit $1$ at $F=0$). Linear coeff: $-\frac{29}{60}i\tau$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
5. `H1_05_sum30_mid`: $h(F) = \frac{1}{30}\sum_{n=0}^{29} e^{-i\tau F (n+1/2)/30} = \frac{\sin(\tau F/2)}{30\sin(\tau F/60)} e^{-i\tau F/2}$. Linear coeff: $-i\tau/2$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
6. `H1_06_sum30_indep`: $h(F) = \left(\frac{1}{30}\sum_{n=0}^{29} e^{-i\tau n/30}\right)^F$. Linear coeff: $\ln|\frac{1}{30}\frac{1-e^{-i\tau}}{1-e^{-i\tau/30}}| - i\frac{29}{60}\tau$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
7. `H1_07_sum30_fulltick`: $h(F) = \frac{1}{30}\sum_{n=0}^{29} e^{-i\tau F n}$ (equals $1$ at $F=0$, $0$ at $F\in\{-1,1,2,3\}$).
   - Prediction: FAIL (degenerate zero off-diagonals).

### Group 2: Euler-Maclaurin ratio and sum-minus-integral differences (to all orders)
8. `H1_08_EM_ratio`: $h(F) = \mathrm{EM}(\tau F) = \frac{i\tau F}{1 - e^{-i\tau F}}$. Linear coeff: $+i\tau/2$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
9. `H1_09_EM_diff_ticks`: $h(F) = 1 + \left(\sum_{n=0}^{F-1} e^{-i\tau n} - \int_0^F e^{-i\tau x}\,dx\right) = 1 + (1 - e^{-i\tau F})\left(\frac{1}{1 - e^{-i\tau}} - \frac{1}{i\tau}\right)$. Linear coeff: $\mathrm{EM}(\tau) - 1 = \frac{i\tau}{2} + \frac{\tau^2}{12} + \dots$.
   - Prediction: FAIL ($\chi^2 > 10^4$).
10. `H1_10_EM_diff_scaled`: $h(F) = 1 + \frac{1 - e^{-i\tau F}}{\tau\sqrt{12}}\left(\frac{1}{1 - e^{-i\tau}} - \frac{1}{i\tau}\right)$. Linear coeff: $\frac{i}{\sqrt{12}}(\mathrm{EM}(\tau) - 1) \approx -\frac{\tau}{2\sqrt{12}} + i\frac{\tau^2}{12\sqrt{12}}$ (modulus $\sim 0.030$, wrong phase).
    - Prediction: FAIL ($\chi^2 > 10^3$).
11. `H1_11_EM_diff_divF`: $h(F) = 1 + \frac{1}{\sqrt{12}}\frac{1 - e^{-i\tau F}}{F}\left(\frac{1}{1 - e^{-i\tau}} - \frac{1}{i\tau}\right)$ (limit $1 + \frac{i\tau}{\sqrt{12}}(\frac{1}{1-e^{-i\tau}}-\frac{1}{i\tau})$ at $F=0$). Nonzero offset at $F=0$, $F$-slope $O(\tau^2)$.
    - Prediction: FAIL ($\chi^2 > 10^4$).
12. `H1_12_EM_30_diff`: $h(F) = 1 + \left(\frac{1}{30}\sum_{n=0}^{29} e^{-i\tau F n/30} - \int_0^1 e^{-i\tau F u}\,du\right)$. Linear coeff: $+i\tau/60$.
    - Prediction: FAIL ($\chi^2 > 10^4$).
13. `H1_13_EM_30_diff_scaled`: $h(F) = 1 + \frac{30}{\tau\sqrt{12}}\left(\frac{1}{30}\sum_{n=0}^{29} e^{-i\tau F n/30} - \int_0^1 e^{-i\tau F u}\,du\right)$. Linear coeff: $+\frac{i}{2\sqrt{12}} \approx +0.1443i$.
    - Prediction: FAIL ($\chi^2 > 100$).

### Group 3: Exact functions involving the chord-over-arc $\frac{1 - e^{-i\tau}}{\tau}$
14. `H1_14_chord_lin`: $h(F) = 1 + \frac{1 - e^{-i\tau}}{\tau\sqrt{12}} F = 1 + \frac{i F}{\sqrt{12}}\int_0^1 e^{-i\tau u}\,du = 1 + c_a F$.
    - Exact linear in $F$ with linear coeff $c_a$.
    - Prediction: PASS in `lib84` mode `P` ($\chi^2 \approx 0.68$); exact fixed-mass score to be checked!
15. `H1_15_chord_disc30_left`: $h(F) = 1 + \frac{i F}{\sqrt{12}}\left(\frac{1}{30}\sum_{n=0}^{29} e^{-i\tau n/30}\right) = 1 + \frac{i F}{30\sqrt{12}}\frac{1 - e^{-i\tau}}{1 - e^{-i\tau/30}}$.
    - Linear coeff has phase $\pi/2 - \frac{29}{60}\tau = \pi/2 - \pi/30 + \pi/900$ (+0.00349 rad shift, outside the $\pm 0.002$ rad angle window).
    - Prediction: FAIL or strong degradation ($\chi^2 \sim 10$–$40$, `maxres > 2`).
16. `H1_16_chord_disc30_mid`: $h(F) = 1 + \frac{i F}{\sqrt{12}}\left(\frac{1}{30}\sum_{n=0}^{29} e^{-i\tau (n+1/2)/30}\right)$.
    - Exact angle $\pi/2 - \pi/30$, modulus $0.2881487$.
    - Prediction: PASS in `lib84` mode `P` ($\chi^2 \approx 0.68$).
17. `H1_17_chord_osc_F`: $h(F) = 1 + \frac{1 - e^{-i\tau F}}{\tau\sqrt{12}}$ (exact chord-over-arc at $F$ frames).
    - Linear coeff at $F=0$ is $i/\sqrt{12}$ (no $-\pi/30$ phase lag), $h(1) = 1 + c_a$, nonlinear.
    - Prediction: FAIL ($\chi^2 > 50$).
18. `H1_18_chord_exp`: $h(F) = \exp\left(\frac{1 - e^{-i\tau}}{\tau\sqrt{12}} F\right) = e^{c_a F}$.
    - Linear coeff $c_a$, nonzero $F^2, F^3$ terms.
    - Prediction: FAIL ($\chi^2 \sim 4400$, like `3h` in run 1786).
19. `H1_19_chord_exp_int`: $h(F) = \int_0^1 \exp\left(\frac{i F}{\sqrt{12}} e^{-i\tau u}\right)\,du = \sum_{m=0}^\infty \frac{(iF/\sqrt{12})^m}{m!}\frac{1 - e^{-im\tau}}{im\tau}$.
    - Linear coeff $c_a$, nonlinear in $F$.
    - Prediction: FAIL ($\chi^2 \sim 4400$).

### Structural conclusion predicted for H1
No nonlinear phase sum/integral/Euler-Maclaurin remainder has linear $F$-coefficient equal to $c_a$ while passing the CKM data when scored as an exact function of $F$: the nonlinear functions (`H1_18`, `H1_19`, `H1_17`) all fail by $\chi^2 \sim 50$–$4400$. Only expressions that are ALREADY linear in $F$ (`H1_14`, `H1_16`) with coefficient $\frac{1 - e^{-i\tau}}{\tau\sqrt{12}}$ pass `lib84` mode `P`.

---

## Pre-registered Candidates for H2 (written BEFORE any scoring code)

### Part H2a: Quark gluon-intermediate paths (and 0 for leptons)
On the colour-blind day $T'$, each quark member (any colour) has 2 gluon-intermediate paths per side, each with $f'_1 + f'_2 = F$; leptons have 0 gluon paths, so any rule restricted to gluon-intermediate paths gives $h_e = h_\nu = (1,1,1)$ for leptons by construction.
Using the chord-over-arc factor per frame $v(f_1, f_2) = \frac{1 - e^{-i\tau}}{\tau}(f_1 + f_2) = \frac{1 - e^{-i\tau}}{\tau} F$ on each gluon-intermediate path (summed over the 2 paths per side, colour-averaged; we also check raw day $T$ colour-averaged), we register **10** structural amplitude candidates:
1. `H2_01_tri6_side`: $a_{\text{path}} = \frac{1}{2\sqrt{6}}$ (total $1/\sqrt{6}$ over the 2 paths, from $6 = 2\times 3$ gluon paths over the 3-side triangle per colour/sector). Net quark slope: $\frac{1}{\sqrt{6}}\frac{1-e^{-i\tau}}{\tau}$ (modulus $0.4075$). Prediction: FAIL ($\chi^2 > 100$).
2. `H2_02_tri6_each`: $a_{\text{path}} = \frac{1}{\sqrt{6}}$ per path (total $2/\sqrt{6}$). Modulus $0.815$. Prediction: FAIL ($\chi^2 > 500$).
3. `H2_03_tri18_side`: $a_{\text{path}} = \frac{1}{2\sqrt{18}}$ (from $18 = 2\times 3\times 3$ gluon paths over triangle $\times$ 3 colours). Modulus $0.2353$. Prediction: FAIL ($\chi^2 > 50$).
4. `H2_04_tri18_each`: $a_{\text{path}} = \frac{1}{\sqrt{18}}$ per path (total $\sqrt{2}/3$). Modulus $0.4705$. Prediction: FAIL ($\chi^2 > 100$).
5. `H2_05_u_overlap_x`: $a_{\text{path}} = \langle x, u \rangle$ (intermediate overlap with $u$). Since $\langle \text{gluon}, u\rangle = 0$ (CRY-851), slope $= 0$ for quarks too! Prediction: FAIL ($h_q = 1$, no mixing).
6. `H2_06_u12_side`: $a_{\text{path}} = \frac{1}{2\sqrt{12}}$ (total $1/\sqrt{12}$ per side, from $u$'s amplitude over the 12 neutral Higgs-shaped roots, or $1/\sqrt{12}$ from $2\times 6$ paths over 6 copy pairs / $2\times 3\times 2$ over $u+d$ triangle). Net quark slope $c_a$, leptons $1$. Prediction: PASS under `lib84` mode `P` ($\chi^2 \approx 0.68$), leptons keep $(\sqrt{2}, 2/9)$ exact.
7. `H2_07_u12_each`: $a_{\text{path}} = \frac{1}{\sqrt{12}}$ per path (total $1/\sqrt{3}$). Modulus $0.576$. Prediction: FAIL ($\chi^2 > 500$).
8. `H2_08_side2`: $a_{\text{path}} = \frac{1}{2\sqrt{2}}$ (total $1/\sqrt{2}$ from 2 paths on a side). Modulus $0.706$. Prediction: FAIL.
9. `H2_09_matter16`: $a_{\text{path}} = \frac{1}{2\sqrt{16}} = \frac{1}{8}$ (from 16 matter-step paths per side; total $1/4$). Modulus $0.250$. Prediction: FAIL ($\chi^2 > 50$).
10. `H2_10_all28`: $a_{\text{path}} = \frac{1}{2\sqrt{28}}$ (from 28 two-step paths per side; total $1/\sqrt{28}$). Modulus $0.1886$. Prediction: FAIL ($\chi^2 > 200$).

Note on `does any definite rule give c for quarks and 1 for leptons`:
- Any rule weighted by $\langle x, u \rangle$ fails because $\langle \text{gluon}, u \rangle = 0$.
- Counting gluon paths over one sector's 3-side triangle gives $N = 6$ ($1/\sqrt{6}$), not $12$ ($1/\sqrt{12}$); getting $12$ requires either counting over all 6 copy-pairs ($2\times 6 = 12$) or over both quark sectors ($2\times 3\times 2 = 12$) or importing $1/\sqrt{12}$ from $u$'s amplitude over the 12 neutral Higgs-shaped roots (CRY-850), plus dividing by the 2 paths per side ($1/2$) and supplying the chord/arc factor $\times F$.

### Part H2b: Lepton-only construction (the 2 extra leptoquark paths) and PMNS mixing
Leptons ($e, \nu$) have 6 leptoquark-intermediate paths per side where quarks (per colour) have 4, giving an excess of 2 leptoquark paths per side for leptons (exact mirror of the 2 gluon paths per side for quarks).
We register **8** lepton-side candidates/tests:
1. `H2L_01_both_ca_koide`: Both $\nu$ and $e$ receive $1 + c_a F$ from their 2 extra leptoquark paths ($h_\nu = 1 + c_a F_u$, $h_e = 1 + c_a F_d$), $e$ on $(\sqrt{2}, 2/9)$ (note: breaks $e$ masses!), $\nu$ on $(\sqrt{2}, 0.4783)$ and $(\sqrt{2}, 2/9)$.
2. `H2L_02_both_ca_efit`: Same $h_\nu = 1 + c_a F_u$, $h_e = 1 + c_a F_d$, with $e$ on its mass-fitted $(A_e, \delta_e)$ nearest $2/9$; $\nu$ on $(\sqrt{2}, 0.4783)$, $(\sqrt{2}, 2/9)$, $\Delta m^2_{21}/\Delta m^2_{31}$-matched, and full $(A_\nu, \delta_\nu)$ scan.
   - Prediction (from run 1786): fails PMNS ($\sin^2\theta_{23} < 0.37$, near $10^{-4}$ at dossier/Koide points).
3. `H2L_03_only_nu_ca`: $e$ stays at $h_e = (1,1,1)$ on $(\sqrt{2}, 2/9)$ (Koide exact!) and ONLY $\nu$ receives $h_\nu = 1 + c_a F_u$; test $\nu$ on $(\sqrt{2}, 0.4783)$, $(\sqrt{2}, 2/9)$, $\Delta m^2$-matched, and full $(A_\nu, \delta_\nu)$ scan.
4. `H2L_04_only_e_ca`: $\nu$ stays at $h_\nu = (1,1,1)$ and ONLY $e$ receives $h_e = 1 + c_a F_d$ (mass-fitted $(A_e, \delta_e)$); test $\nu$ on $(\sqrt{2}, 0.4783)$, $(\sqrt{2}, 2/9)$, and scan.
5. `H2L_05_lq_diff_exact_chord`: Compute the actual E8 $(\text{lepton} - \langle\text{quark}\rangle_{\text{colour}})$ difference over all leptoquark-intermediate matter-step paths on both $T$ and $T'$, check $\langle x, u \rangle$ on those intermediates, and test:
   - weight $a = \frac{1}{2\sqrt{12}}$ with $v = \frac{1 - e^{-i\tau}}{\tau}(f_1 + f_2)$ on the $(\ell - q)$ leptoquark path difference (and also weighted by $\langle x, u \rangle$!).
6. `H2L_06_lq_diff_tick`: Same $(\ell - q)$ leptoquark path difference with tick/half/kappa phase rules (`prod, first, second, diff`) and $a \in \{1/(2\sqrt{12}), 1/\sqrt{12}, 1/2\}$.
7. `H2L_07_lq_diff_only_nu_uweight`: Weight the leptoquark paths by $\langle x, u \rangle$ (if nonzero for some leptoquarks and different between $e$ and $\nu$!).
8. `H2L_08_both_ca_conj`: Same as `H2L_02` with $h_\nu = 1 + \bar{c}_a F_u$ or $h_e = 1 - c_a F_d$ (opposite sign on $\ell - q$ relative to $q - \ell$!).
   - Wait: notice $q - \ell$ is $+2$ gluon paths minus $2$ leptoquark paths! So if a single rule assigns $+c_a/2$ per gluon path and $-c_a/2$ per leptoquark path (Wait: then quarks ALSO have 4 leptoquark paths, so quarks would get $2 - 4 = -2$ and leptons $0 - 6 = -6$! Only in the difference $q - \ell$ vs $\ell - q$ is the excess $\pm 2$). Still worth checking opposite signs $(1 + c_a F_u, 1 - c_a F_d)$ and $(1 - c_a F_u, 1 - c_a F_d)$!

Prediction for H2b overall: We expect NO lepton-side rule from the 2 extra leptoquark paths to reproduce all three PMNS angles $\sin^2\theta = (0.307, 0.546, 0.0220)$ cleanly, because $h(F)$ close to $1$ with $|c_a| \approx 0.29$ is still a small perturbation around the family circulant unless a neutrino degeneracy or non-circulant symmetry-breaking occurs; we will inspect the actual E8 leptoquark paths first and report every number honestly.

---

## Results (computed after pre-registration above)

Scripts in `sims/batch4/MixingSlope/`:
- `scorer.py`: dual scorer implementing exact fixed-mass CKM scoring (solving `(s_u, d_u, s_d, d_d)` via `sector_solutions` with zero mass-ratio error, scoring the 5 PDG 2026 CKM observables) and `lib84.py` mode `P` (plus `SIGQ * 0.1` and `SIGQ * 0.01` polishing sensitivity).
- `h1_candidates.py` (`h1_output.txt`, `h1_results.json`): exact sympy identities, Taylor series to $O(F^3)$, and dual scoring for all 19 pre-registered H1 candidates plus 3 baseline references (`REF_c0_lead`, `REF_cb_EMconj`, `REF_cov`).
- `h2_paths.py` (`h2_output.txt`, `h2_results.json`): exact E8 path verification, dual scoring of all 10 H2a gluon-path amplitude rules, inspection of all 6 lepton vs 4 quark leptoquark-intermediate paths, and PMNS scoring of all 8 H2b lepton-side rules (including full `(A_nu, delta_nu)` scan across all 36 `H2L_06` rules on both `T'` and `T`, plus unrestricted scan across all 4 electron branches x all 6 neutrino mass permutations; PMNS sigmas `(0.013, 0.020, 0.0007)` and `dm21/dm31 ~ 0.0296` flagged as from memory, unverified).
- `h3_predictions.py` (`h3_output.txt`), `island_areas.py`: exact-mass vs `lib84-P` polishing audit (with signed `J`), direct `least_squares` exact-MQ island minimum, 1000-point disk + dense 36000-point (`0.01 deg`) phase-circle chance rates, unclipped island areas, and unused predictions (electron, lepton mixing, cyclic 4x4 copy-4 table across all 3 `k`-branches).

### 1. H1 summary
- Exact identity verified: $c_a = \frac{1 - e^{-i\tau}}{\tau\sqrt{12}} = \frac{i}{\sqrt{12}}\langle e^{-i\tau u}\rangle_{u\in[0,1]} = \frac{i/\sqrt{12}}{\mathrm{EM}(\tau)} \approx 0.030120 + 0.286569\,i$.
- **Under exact fixed-mass scoring (holding `MQ` exact): 0 of 19 H1 candidates (and 0 of 3 references) hit all 5 CKM observables within $2\sigma$.**
  - `H1_14_chord_lin` ($1 + c_a F$): exact-mass $\chi^2 = 130.28$, `maxres = 10.97` ($|V_{us}| = 0.21782$ against $0.22517(68)$, $|V_{ub}| = 0.004027$ at $+2.93\sigma$).
  - `H1_16_chord_disc30_mid`: exact-mass $\chi^2 = 130.25$, `maxres = 10.97`.
  - `REF_c0_lead`: exact-mass $\chi^2 = 106.18$, `maxres = 9.86`.
  - `REF_cb_EMconj`: exact-mass $\chi^2 = 84.73$, `maxres = 8.74`.
  - All 16 nonlinear H1 candidates (`H1_01..13`, `H1_17..19`) and `H1_15_chord_disc30_left` fail BOTH exact-mass ($\chi^2 \ge 90.1$) AND `lib84-P` ($\chi^2 \ge 26.4$).
- **Under `lib84.py` mode `P` (polishing `(s_u, d_u, s_d, d_d)` with `SIGQ = (0.20, 0.05, 0.10, 0.08)`): 2 of 19 H1 candidates hit ($\chi^2 < 36$, `maxres < 2`), both linear in $F$:**
  - `H1_14_chord_lin` ($1 + c_a F$): `chi2 = 0.684`, `maxres = 0.593`.
  - `H1_16_chord_disc30_mid` (midpoint discrete 30-subtick linear form): `chi2 = 0.684`, `maxres = 0.592`.
  - `H1_15_chord_disc30_left` (left-endpoint discrete 30-subtick linear form): `chi2 = 26.43`, `maxres = 4.30` (fails because of the $+\pi/900 = +0.00349$ rad shift).
  - Crucial polishing dependence: tightening `SIGQ` by $10\times$ (`SIGQ * 0.1`, comparable to PDG 2026 quark-mass uncertainties of $\sim 0.35\%$ on $m_c$ and $\sim 0.75\%$ on $m_s$ from `sims/run1783/pdg/`) pushes `H1_14` to $\chi^2 = 36.90$, `maxres = 4.73` (`hit = False`); at `SIGQ * 0.01`, $\chi^2 = 127.06$, `maxres = 10.70`.
  - Note on nonlinear exact functions having linear coeff $c_a$: `H1_18_chord_exp` ($e^{c_a F}$) gives exact-mass $\chi^2 = 30586$, `lib84-P` $\chi^2 = 4430$; `H1_19_chord_exp_int` gives exact-mass $\chi^2 = 29163$, `lib84-P` $\chi^2 = 4377$.

### 2. H2a summary (gluon-intermediate paths)
- Verified on E8 (`paths.json`): $\langle \text{gluon}, u \rangle = 0$ identically; all 2 gluon-intermediate paths per quark member per side satisfy $f_1 + f_2 = F$ and $f'_1 + f'_2 = F$ on both $T$ and $T'$. Leptons have 0 gluon paths, so all H2a rules keep leptons at $h_e = h_\nu = (1, 1, 1)$.
- Of the 10 pre-registered H2a rules:
  - `H2_05_u_overlap_x` ($\langle x, u\rangle$) gives slope $0$ ($\chi^2 > 2\times 10^6$).
  - Triangle-count normalisations (`1/sqrt(6)`, `1/sqrt(18)`, etc.) all fail both scorings ($\chi^2 \ge 1395$).
  - Only `H2_06_u12_side` ($a_{\text{path}} = \frac{1}{2\sqrt{12}}$, total $\frac{1}{\sqrt{12}}$ over the 2 gluon paths per side, reproducing $1 + c_a F$ for quarks and $1$ for leptons) passes `lib84-P` ($\chi^2 = 0.684$, `maxres = 0.593`), while failing exact-mass scoring ($\chi^2 = 130.28$, `maxres = 10.97`).

### 3. H2b summary (2 extra leptoquark paths and PMNS)
- In E8 (`paths.json`), leptons have 6 leptoquark-intermediate paths per side vs 4 for quarks (per colour). All intermediates $x$ appearing in these paths (for `u, d, e, nu`) have $\langle x, u \rangle = 0$ (hence `H2L_07` gives $h_\nu = h_e = 1$, zero mixing).
- On `T'`, $\nu - \langle u \rangle$ leaves exactly $+2$ paths at $(f'_1, f'_2) = (f'(e_1), f'(e_2))$ summing to $F_u$; for $e - \langle d \rangle$ on `(1,2)` the multiset difference is $4(2,1) - 1(-2,5) - 1(6,-3)$ (net count $+2$, each pair summing to $F_d = 3$!). Thus the chord-over-arc sum `H2L_05` gives $h_\nu = 1 + c_a F_u$, $h_e = 1 + c_a F_d$, identical to `H2L_02`.
- None of the 8 pre-registered lepton-side rules reproduces PMNS $\sin^2\theta = (0.307, 0.546, 0.0220)$ (using memory-origin, unverified uncertainties `(0.013, 0.020, 0.0007)` and $\Delta m^2_{21}/\Delta m^2_{31} \approx 0.0296$):
  - `H2L_02`/`H2L_05` at dossier $(\sqrt{2}, 0.4783)$: $(0.9417, 0.0001, 0.00073)$; at Koide $(\sqrt{2}, 2/9)$: $(0.9295, 0.0001, 0.00106)$; NO `+++` scan best: $25.01\sigma$ ($43.63\sigma$ with $\Delta m^2$ cut); unrestricted (all 4 $e$-branches $\times$ 6 $\nu$-perms): $21.69\sigma$.
  - `H2L_03` ($e$ kept at $1$ / exact $(\sqrt{2}, 2/9)$, only $\nu$ gets $1 + c_a F_u$): dossier $(0.0123, 0.0062, 0.00896)$; Koide $(0.0187, 0.0071, 0.00932)$; NO `+++` scan best: $26.07\sigma$ ($32.22\sigma$ with $\Delta m^2$ cut); unrestricted: $26.07\sigma$.
  - `H2L_06` (full `(A_nu, delta_nu)` scan across all 36 tick/half/kappa rules on `T'` and 36 on `T`): NO `+++` best is `22.41 sigma` (`kappa prod a=1/(2sqrt12)` on `T'` and `T`); unrestricted (all 4 $e$-branches $\times$ 6 $\nu$-perms) best is `19.37 sigma` (`T kappa diff a=1/sqrt12`).
  - `H2L_08a/b/c` (sign/conjugate flips): NO `+++` best is $\ge 22.98\sigma$ ($\ge 27.27\sigma$ with $\Delta m^2$ cut); unrestricted best across all 4 $e$-branches $\times$ 6 $\nu$-perms is **`18.12 sigma`** (`H2L_08a`, `br=-++`, `perm=(2, 1, 0)`).

### 4. H3 audit summary (added after review fixes)
- **Signed $J$:** $c_a$ gives $J = -3.1614\times 10^{-5}$ (`lib84-P`) and $J = -3.2724\times 10^{-5}$ (`exact-MQ`), opposite in sign to PDG $+3.16\times 10^{-5}$; $\bar{c}_a$ gives $+J$.
- **Exact-MQ island minimum (`least_squares`):** $c = 0.031016 + 0.292217\,i$ ($|c| = 0.293858$, $+1.982\%$ vs $|c_a|$), $\chi^2 = 5.0650$, `maxres = 1.6954`.
- **Unclipped island areas (`boundary=0`):**
  - `lib84-P` (`Re in [0.0290, 0.0314]`, `Im in [0.2814, 0.2934]`, `268/1748` pts): single $1.072\times 10^{-5}$, doubled $2.144\times 10^{-5}$, disk fraction ($|c|\le 0.5$) $2.730\times 10^{-5}$, $E[\text{hits}\mid k=28] = 7.644\times 10^{-4}$.
  - `exact-MQ` (`Re in [0.0305, 0.0316]`, `Im in [0.2908, 0.2931]`, `135/1581` pts): single $1.350\times 10^{-6}$, doubled $2.700\times 10^{-6}$, disk fraction $3.438\times 10^{-6}$, $E[\text{hits}\mid k=28] = 9.626\times 10^{-5}$.
- **Dense 36000-point (`0.01 deg`) phase circle at $|c| = |c_a|$:** `exact-MQ` hits `0/36000`; `lib84-P` hits `36/36000 = 1.000e-3` (`[83.92, 84.09]` and `[275.91, 276.08]` deg), $E[\text{hits}\mid k=28] = 0.0280$.
- **Copy-4 cyclic `4x4` table across all 3 $k$-branches (using `F_d_comp` for $d, e$):** `m_1/m_3(4gen) in [9e-6, 0.115]`, `m_2/m_3(4gen) in [0.259, 0.655]`, `m_4/m_3(4gen) in [1.673, 54.39]`, and across all 9 `(ku, kd)` pairs `|V4_us| in [0.0465, 0.6347]`, `|V4_cb| in [0.0509, 0.8110]`, `|V4_ub| in [0.0164, 0.8702]`.

## Predictions scored
- **H1**: All 19 predictions held! In particular, `H1_15_chord_disc30_left` failed at $\chi^2 = 26.43$ (`maxres = 4.30`) due to the $+\pi/900$ phase shift as predicted, while `H1_14` and `H1_16` passed `lib84-P` at $\chi^2 = 0.684$ (`H1_18`, `H1_19` failed at $\chi^2 \sim 4400$ as predicted). What was NOT predicted before running: the sharp gap between exact fixed-mass scoring ($\chi^2 = 130.28$, `maxres = 10.97`) and `lib84-P` polishing ($\chi^2 = 0.684$).
- **H2a**: All 10 predictions held (`H2_05` gave 0; triangle normalisations failed; only `H2_06` passed `lib84-P` while failing exact-mass).
- **H2b**: Overall negative prediction held (0/8 lepton rules match PMNS; $\ge 22.4\sigma$ NO `+++`, $\ge 18.1\sigma$ unrestricted).

## Slips and limits
- Slip in pre-run note for `H1_10_EM_diff_scaled` (line 59 above): wrote $(i/\sqrt{12})(\mathrm{EM}(\tau)-1)$ (modulus $\sim 0.030$), forgetting that dividing by $\tau$ cancels the leading $\tau$ in $\mathrm{EM}(\tau)-1$ to yield $-0.005042 + 0.144338\,i$ (modulus $0.1444$).
- Slip during exploration: `h1_candidates.py` initially stalled on `sp.series(Sum(...)^F)` and was simplified to closed-form geometric sums before scoring.
- Slip noted in prior runs' prose (`run1785`/`run1786`): the passing branch `(+-+, +-+)` has negative *second-generation* eigenvalues (`m_c, m_s` eigenvalues negative, algebraically lowest because `|-0.492| > |+0.112|`), not the lightest-mass (`u, d`) eigenvalue.
- Limits: masses at mixed scales (`MQ` in `lib83.py`), no QCD running, left rotations only, masses $= |\text{eig}|^2$, PMNS central values `(0.307, 0.546, 0.0220)`, uncertainties `(0.013, 0.020, 0.0007)`, and $\Delta m^2_{21}/\Delta m^2_{31} \approx 0.0296$ from memory (unverified).
