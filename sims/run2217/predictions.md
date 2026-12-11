# run2217: predictions, written before any pairing energy or fit was computed

Everything here is a GUIDE (exploring): every number at the end is a fit to measured binding.

## Searched first

- `registry.py find` "pairing BCS", "pairing correction Strutinsky", "odd-even staggering blocking", "nuclear chart deformed",
  "odd nuclei pairing": 0 records each.
- `seen.py` "BCS", "pairing gap", "blocking", "pairing correction": only unrelated hits (Lean matrix names, CRY-1945 pairing as
  a matching of slots, the old map's nuclear gamma); and run 2209's own limit line "No pairing: neither the BCS occupation
  in the shell sum nor the pairing correction".
- Nearest records: CRY-2019, CRY-2020 (run 2206, spherical Strutinsky from control B), CRY-2021, CRY-2022 (run 2208: walk
  shells replace the chart's hand shells, 2.094 / 2.676 MeV; odd() is the chart's pairing term), CRY-2032, CRY-2033 (run 2209:
  deformed shapes; on 642 even-even nuclei five + s E_micro 2.265 -> 1.511, chart + s E_micro 1.746 -> 1.647; 90% deformed).
  No BCS pairing, no blocking and no odd-A or odd-odd microscopic energy exists on either map.

## What is done (set-up; all put in, from memory, counted in lab_notes)

1. Run 2209's deformed levels, unchanged physics; a vectorised copy of its matrix assembly (checked equal to its levels).
   Chart grid beta2 in {-0.2, -0.1, -0.05, 0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4}, beta4 = 0 (three more points
   than run 2209 near the sphere, where pairing matters). The set of 25 nuclei: run 2209's grid, beta2 -0.3..0.5 step 0.05,
   beta4 in {-0.08, ..., 0.12}.
2. Pairing, MAIN choice (pre-registered): BCS with constant strength G in a window of n_w = round(rho~ hw(A)) twofold
   levels below and above the Fermi level, G fixed per nucleus, kind and shape by the average-gap method: the uniform
   spectrum of the Strutinsky smooth density rho~ (pairs per unit energy at lambda~) gives the average gap
   Delta~ = 12/sqrt(A) MeV. The Strutinsky-consistent correction is
   $$\delta P = P - \tilde P,\quad P = E_{BCS} - E_{sharp},\quad
     \tilde P = \tfrac{\tilde\rho}{2}\sum_{\pm}\Omega_\pm\left(\Omega_\pm - \sqrt{\Omega_\pm^2+\tilde\Delta^2}\right),$$
   $\Omega_\pm$ the window's half-widths $n_\pm/\tilde\rho$ (derived here for a uniform spectrum; to second order
   $\tilde P \approx -\tfrac12\tilde\rho\tilde\Delta^2$). $E_{BCS} = \sum 2v^2\varepsilon - \Delta^2/G$ (the $G\sum v^4$
   term dropped on both sides). Blocking: an odd nucleon sits in one of the three levels nearest the Fermi level, the
   lowest total kept. The variant: constant gap Delta = 12/sqrt(A) (no collapse), the same P~.
3. Energy: $E(\beta) = c\,[\delta E_{shell} + \delta P_n + \delta P_p](\beta) + E_{LD,def}(\beta)$, c = 490.7 MeV per walk
   unit (run 2209's c_hw), the gap converted with the same c. $E_{micro} = E(\beta_{min})$.
4. All measured nuclei with Z, N >= 2 (2540) plus the neighbours the half-life rules need; nuclei the rules reach that are not
   computed get E_micro = 0, and the count of measured nuclei whose binding the no-loss rule takes from such a nucleus is
   reported. Light nuclei (Z or N < 8) are computed with the same well and included; A < 16 is reported apart.
5. Fits: (a) textbook five (with the textbook delta/sqrt(A)) + s E_micro, fitted on all 2540 like run 2158; (a') the same
   without the textbook delta term; (b) run 2208's A0 + s E_micro; (b') the same with odd() removed; (c) the chart + s E_micro.
   (b), (c) fitted on the chart's 2457 as test_nucleus.refit() and evaluated with the no-loss rule on all 2540, as run 2208.
   Half-lives exactly as make_nuclear_chart.py (lifetimes(), half_life_numbers(); three clock numbers refitted).

## Predictions

| | prediction | confidence |
|---|---|---|
| P0 | the vectorised levels equal run 2209's to 1e-12; for an equally spaced spectrum delta P = P - P~ is within 0.1 MeV of 0 | 90% |
| P1 | even-even nuclei (Z, N >= 8) with abs(beta2) >= 0.1 drop from 90% to 55-75% | 60% |
| P2 | deformation gains: rare earths mean 13.9 -> 6-10 MeV, actinides 9.1 -> 4-8 MeV | 60% |
| P3 | shapes kept: rare-earth beta2 mean 0.25-0.30, actinides 0.20-0.24, the four doubly magic at 0 | 75% |
| P4 | the main and constant-gap choices give beta2 within 0.05 for the deformed set | 70% |
| P5a | (a) on all 2540: textbook 2.506 -> 1.45-1.75 MeV mean | 60% |
| P5b | (b) A0 + s E_micro: 2.425 -> 1.85-2.10 (better than run 2208's spherical 2.094) | 55% |
| P5c | (c) chart + s E_micro: 1.687 -> 1.55-1.67 | 65% |
| P6 | some formula on the walk's shells, (a) or (b), beats the chart's 1.687 on all 2540 | 50% (most likely (a)) |
| P6' | the same formula also beats rho = 0.859 on half-lives | 25% |
| P7 | rms: (a) stays above the chart's 2.213 (the light nuclei) | 60% |
| P8 | with BCS blocking, dropping the textbook delta term from (a) costs < 0.1 MeV; dropping odd() from (b) costs < 0.15 MeV | 50% |
| P9 | regions in (a): N or Z = 50 and 82 signed miss within +-1.5; rare earths 150-190 below 1.2; light 16-60 worse than the chart | 55% |
| P10 | N = 126 no longer the worst in (c) (run 2209: -3.04 there), because pairing collapses at the closed shell and delta P > 0 there | 50% |

Not predicted in numbers: the odd-odd nuclei and the drip edges.
