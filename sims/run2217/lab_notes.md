# run2217: BCS pairing with blocking in the walk's deformed shell sum; the whole measured chart

We want the nuclear chart to rest on the walk's shells, not on hand-put ones ("a much truer formula ... less stuff put
in"). This run adds the missing pairing to run 2209's deformed Strutinsky sum. It includes the odd nuclei, and fits the
whole measured chart three ways. **Everything here is a GUIDE: every fitted number is a fit to measured binding.**

## Short answer

- **One walk-shell formula beats the chart on binding, narrowly, and only with a cut chosen after seeing a failure.**
  - It is (b-Gb): the chart without its hand shells (run 2208's A0), plus s times the deformed walk-shell energy, with
    BCS pairing restricted to bound levels. It gets **1.660 / 2.19 MeV** on all 2540, against the chart's 1.687 / 2.213.
  - On half-lives it **loses clearly: rho = 0.776** against 0.859.
  - It has one more fitted number (3 against 2) and more put-ins, not fewer.
- **No walk-shell formula beats the chart on both binding and half-lives.**
  - The one that edges past it on half-lives is (b'-Db): A0 without odd(), constant-gap pairing, bound levels only.
    It gets rho = 0.862, but 2.02 / 2.64 MeV on binding.
- With the pre-registered pairing (constant G, continuum included), every walk-shell formula loses on both counts:
  (a) 1.92 / 2.74 with rho 0.791, and (b) 2.13 / 2.78 with rho 0.738.
- Keeping the hand shells and adding the term, (c) chart + s E_micro, gives **1.56 / 2.00 MeV** (rho 0.819). That is
  the best binding of the run, but it rests on the hand shells as well.

## Searched first

- `registry.py find` returned 0 records for each of:
  - "pairing BCS";
  - "pairing correction Strutinsky";
  - "odd-even staggering blocking";
  - "nuclear chart deformed";
  - "odd nuclei pairing".
- `seen.py` found only unrelated hits for "BCS", "pairing gap", "blocking" and "pairing correction". The one exception is
  run 2209's own limit line, "no pairing".
- Read before running:
  - run 2206 (CRY-2019, CRY-2020);
  - run 2208 (CRY-2021, CRY-2022: walk shells replace hand shells at 2.094 / 2.676; odd() is the chart's pairing term);
  - run 2209 (CRY-2032, CRY-2033: deformed shapes; 642 even-even, five + s E_micro 1.511; 90% deformed);
  - `src/python/physics/nucleus.py`, `paper/figures/make_nuclear_chart.py`.
- No BCS, no blocking and no microscopic energy of odd nuclei exists on either map.

## Tested

1. **Levels.** Run 2209's deformed well and basis, imported, with its block assembly vectorised (`Nuc.levels_fast`).
   - Chart grid: beta2 in {-0.2, -0.1, -0.05, 0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4}, beta4 = 0.
   - The 25-nucleus set uses run 2209's grid: beta2 from -0.3 to 0.5 in steps of 0.05, by beta4 in {-0.08, ..., 0.12}.
   - Stored per shape: the Strutinsky sharp and smooth sums, the smooth Fermi level and the smooth density, and 81 levels
     around the Fermi level.
2. **Pairing** on twofold levels (constant G is the pre-registered main choice).
   - Window: n_w = round(rho~ hw(A)) levels below and above the Fermi level, where rho~ = g~(lambda~)/2 is the
     Strutinsky smooth density of twofold levels.
   - The strength G is fixed for each nucleus, kind and shape by the average-gap method:
     $$\frac1G = \frac{\tilde\rho}{2}\sum_\pm \operatorname{arsinh}\frac{\Omega_\pm}{\tilde\Delta},\qquad \tilde\Delta = \frac{12}{\sqrt A}\ \mathrm{MeV},\qquad \Omega_\pm = n_\pm/\tilde\rho.$$
   - The correction, consistent with Strutinsky, is
     $$\delta P = (E_{BCS} - E_{sharp}) - \tilde P,\qquad \tilde P = \frac{\tilde\rho}{2}\sum_\pm \Omega_\pm\big(\Omega_\pm - \sqrt{\Omega_\pm^2 + \tilde\Delta^2}\big),$$
     $$E_{BCS} = \sum_k 2v_k^2\varepsilon_k - \frac{\Delta^2}{G}.$$
   - P~ was derived here for a uniform spectrum. To second order it is $\tilde P \approx -\tfrac12\tilde\rho\tilde\Delta^2$.
     The $G\sum v^4$ term is dropped on both sides.
   - If the gap equation has no solution, Delta = 0 (collapse).
   - **Blocking:** the odd nucleon sits in one of the three levels nearest the Fermi level, and the lowest total is kept.
   - **Variant D (constant gap):** Delta = Delta~ throughout, with the same P~.
   - **Post hoc variant "b"** (Gb, Db): levels at or above 0, the discretised continuum, are left out of BCS, and the
     window's upper width counts only the bound levels there. It was added after the set showed the failure described
     under Results.
3. **Energy.** $E(\beta) = c\,[\delta E_{shell} + \delta P_n + \delta P_p](\beta) + E_{LD,def}(\beta)$, with c = 490.7 MeV per walk
   unit (run 2209's c_hw). The gap is converted with the same c. $E_{micro} = E(\beta_{min})$ on the grid (no refinement on
   the chart).
4. **Nuclei.** All 2540 measured nuclei (Z, N >= 2) and their neighbours read by the half-life rules: 3242 in all, every
   one with a Strutinsky crossing.
   - Light nuclei (Z or N < 8) are computed with the same well and included unchanged. A < 16 is reported on its own.
   - The no-loss rule reaches 14101 further nuclei. Those get E_micro = 0, and no measured nucleus is held from one of
     them (checked for b, b-Gb and c-Gb).
5. **Fits.**
   - (a) the textbook five (with a_p delta/sqrt(A)) + s E_micro, fitted on all 2540 (run 2158's way); (a') the same with
     the delta term dropped.
   - (b) run 2208's A0 + s E_micro; (b') the same with odd() removed.
   - (c) the chart + s E_micro.
   - (b) and (c) are fitted on the chart's 2457 nuclei and evaluated with the no-loss rule on all 2540, as run 2208 did.
   - Half-lives: `make_nuclear_chart.lifetimes()` and `half_life_numbers()`, unchanged, with the three clock numbers refitted.

## Checks (out_check.txt)

- The vectorised levels equal run 2209's `levels()` to 1e-15 (four nuclei, both kinds, light and heavy).
- Uniform spectrum, even nucleon number: delta P = 1/(12 rho) exactly (+0.082 MeV at rho = 1/MeV). That is the
  discreteness term of a sharp sum on a lattice of levels, so the average subtraction is right.
- Uniform spectrum, odd nucleon number: blocking costs +0.2 to +2.3 MeV, of the order of Delta~ (the odd-even mass
  difference). The constant gap costs about half that.

## Predictions (predictions.md, written before any pairing energy) against what was found

| | predicted | found | |
|---|---|---|---|
| P0 | levels exact; uniform dP ~ 0 | 1e-15; 1/(12 rho) | held |
| P1 | e-e deformed 90% -> 55-75% | G 45%, Gb 52%, D 62%, Db 65% (no pairing, same grid: 82%) | G failed (too few); D held; Gb just below |
| P2 | gain rare earths 6-10, actinides 4-8 MeV | G 4.9 / 2.1; Gb 6.3 / 5.1; D 10.3 / 5.9 | **G failed**; Gb held; D at the top |
| P3 | shapes kept (0.25-0.30, 0.20-0.24, magic 0) | G: rare earths 0.264, actinides **0.177** (Th-232, U-234 spherical); Gb 0.279 / 0.231 / 0 | **G failed**; Gb held |
| P4 | G and D within 0.05 | not for Th-232, U-234; Gb and Db within 0.02 | G failed |
| P5a | (a) 1.45-1.75 | G 1.92; Gb 1.71 | G failed; Gb held |
| P5b | (b) 1.85-2.10 | G 2.13; Gb **1.66** | G failed; Gb better than predicted |
| P5c | (c) 1.55-1.67 | G 1.56; Gb 1.58 | held |
| P6 | a walk-shell formula beats 1.687 (50%) | only b-Gb, 1.660 (post hoc cut) | held only with the post hoc cut |
| P6' | and beats rho 0.859 (25%) | b-Gb 0.776 | **failed** |
| P7 | (a) rms above 2.213 | 2.74 (G), 2.44 (Gb) | held |
| P8 | drop delta from (a): < 0.1; drop odd() from (b): < 0.15 | a-Gb -> a'-Gb +0.02; b-Gb -> b'-Gb **+0.22** | first held, second failed (but rho 0.776 -> 0.847) |
| P9 | (a): 50 and 82 within +-1.5; rare earths < 1.2; light worse than chart | G: +1.57, +1.86, 1.34; Gb: -0.31, +0.72, 1.41; light 2.20 / 2.90 against 2.10 | G failed; Gb half held; light held |
| P10 | N = 126 in (c) better than run 2209's -3.04 | G -1.98; Gb -3.29 | G held, Gb failed |

## Results

### Set (out_set.txt; c = 490.7 MeV per walk unit; set_minima.json)

| | rare earths Gd-Yb: beta2, gain | actinides Th-Cm: beta2, gain | doubly magic | dP at the sphere, rare earths |
|---|---|---|---|---|
| no pairing (run 2209) | 0.287, 13.9 MeV | 0.229, 9.1 | spherical | 0 |
| constant G (main) | 0.264, 4.9 | **0.177**, 2.1 (Th-232, U-234 spherical) | spherical; Sn-132 dP = **-3.7** | -8 to -15 |
| constant G, bound (post hoc) | **0.279, 6.3** | **0.231, 5.1** | spherical; dP +1.4 to +3.2 | -3.5 to -10 |
| constant gap | 0.281, 10.3 | 0.223, 5.9 | spherical; dP +1.1 to +2.1 | -2 to -5 |
| constant gap, bound | 0.282, 10.4 | 0.230, 6.7 | spherical | -1.5 to -5 |

- **Why the main choice failed.** In this well at c_hw the neutron Fermi level of heavy nuclei sits only 0.6 to 2 MeV
  below zero. Examples of the smooth Fermi level lambda~: Sn-132 -0.6, Pb-208 -1.2, Th-232 -0.8 MeV. The pairing window
  above it therefore holds tens of discretised continuum levels at about 0. Constant G scatters pairs into them:
  - Sn-132's neutrons get P = -5.6 MeV despite N = 82;
  - Th-232 at the sphere gets P = -13.0 MeV.

  This is the well's known shallowness at this unit (run 2208: 251 nuclei fill into the pseudo-continuum), now amplified
  by pairing. Leaving out levels at or above zero restores the textbook pattern: magic nuclei collapse to Delta = 0
  with dP > 0. It is post hoc and counted as a put-in.
- With the bound cut, beta4 keeps run 2209's trend: + in Gd and Dy, 0 in Er, - in Yb, and + in the actinides.

### Chart shapes (out_fit.txt; 642 even-even, Z, N >= 8)

| | deformed (abs(beta2) >= 0.1) | rare earths 150-190 | A > 220 | N or Z magic |
|---|---|---|---|---|
| no pairing | 82% | 99%, gain 7.7 | 88% | 41% |
| G | 45% | 92%, 2.5 | 55% | 10% |
| Gb | 52% | 89%, 2.8 | 88% | **2%** |
| D | 62% | 99%, 5.5 | 78% | 14% |

The 90% of run 2209 was on a coarser grid; on this grid, without pairing, the share is 82%.

**Odd-even staggering of E_micro**, E(odd N) minus the mean of its even neighbours, against the textbook
$12/\sqrt A$ (1.43, 1.07, 0.89, 0.79 MeV at A = 70, 125, 180, 230):

| A | no pairing | G | Gb | D |
|---|---|---|---|---|
| 40-100 | +0.32 | +1.61 | +1.19 | +0.93 |
| 100-150 | +0.19 | +1.38 | +0.90 | +0.71 |
| 150-208 | +0.13 | +1.05 | +0.78 | +0.50 |
| > 208 | +0.09 | +1.15 | +0.44 | +0.51 |

Blocking supplies the odd-even step from the walk's levels.

### Binding on all 2540 (MeV, measured less calculated)

Entries are mean |miss| / rms. The region columns add the mean signed miss.

| formula | fitted | all 2540 | N or Z = 50 | N or Z = 82 | N = 126 | A > 208 | 150-190 | light 16-60 | A < 16 | half-lives rho (2282) / beta direction / stable called stable |
|---|---|---|---|---|---|---|---|---|---|---|
| **chart (CRY-1869)** | 2 | **1.687 / 2.213** | 2.70 +2.70 | 2.35 +1.92 | 1.13 -1.07 | 2.23 -1.90 | 1.11 +0.85 | 2.10 | 1.64 | **0.859** / 1838 / 158 |
| textbook five (control) | 5 | 2.51 / 3.54 | 4.05 | 4.43 | 5.33 | 3.51 | 0.81 | 3.34 | 5.41 | 0.778 / 1831 / 148 |
| (a) five + s E_micro, G | 6 | 1.92 / 2.74 | 1.74 +1.57 | 3.28 +1.86 | 3.81 +3.61 | 2.73 | 1.34 | 2.20 | 5.80 | 0.791 / 1808 / 152 |
| (a-Gb) | 6 | 1.71 / 2.44 | 1.35 -0.31 | 1.06 +0.72 | 0.97 -0.33 | 1.93 -1.64 | 1.41 +1.40 | 2.90 | 5.90 | 0.825 / 1833 / 169 |
| (a'-Gb) no delta term | 5 | 1.73 / 2.47 | 1.29 | 1.11 | 0.94 | 1.95 | 1.47 | 2.92 | 6.02 | 0.843 / 1834 / 159 |
| A0: chart without hand shells | 2 | 2.43 / 3.20 | 3.65 | 4.32 | 5.33 | 2.40 | 1.02 | 3.06 | 1.92 | 0.764 / 1836 / 150 |
| (b) A0 + s E_micro, G | 3 | 2.13 / 2.78 | 1.93 +1.41 | 3.59 +2.03 | 4.29 +3.95 | 2.22 | 1.18 | 2.92 | 2.00 | 0.738 / 1826 / 162 |
| **(b-Gb)** | 3 | **1.660 / 2.19** | 2.22 -1.00 | 1.30 +0.10 | 1.39 -0.20 | **1.19** -0.17 | 1.03 +0.57 | 2.73 -1.03 | 2.38 | 0.776 / 1842 / 169 |
| (b-Db) | 3 | 1.71 / 2.28 | 2.00 | 1.13 | 1.41 | 1.28 | 0.89 | 3.06 | 2.45 | 0.804 / 1843 / 162 |
| (b'-Gb) no odd() | 3 | 1.88 / 2.44 | 2.30 | 1.31 | 1.51 | 1.15 | 1.26 | 3.30 | 1.79 | 0.847 / 1844 / 151 |
| (b'-Db) no odd() | 3 | 2.02 / 2.64 | 2.12 | 1.29 | 1.61 | 1.27 | 1.15 | 3.82 | 2.07 | **0.862** / 1843 / 130 |
| (c) chart + s E_micro, G | 3 | **1.56 / 2.00** | 1.45 +1.44 | 1.83 +0.77 | 1.98 -1.98 | 2.53 | 1.22 | 1.92 | 1.58 | 0.819 / 1835 / 169 |
| (c-Gb) | 3 | 1.58 / 2.04 | 1.13 | 2.04 | 3.29 -3.29 | 2.30 | 1.32 | 2.15 | 1.65 | 0.840 / 1844 / 175 |
| (c-None) | 3 | 1.61 / 2.09 | 1.40 | 2.13 | 3.18 | 2.30 | 1.23 | 2.24 | 1.72 | 0.857 / 1842 / 169 |

Fitted values (Gb):

- s = 0.92 in (a), with a_p = 5.19 (12.59 without E_micro);
- s = 0.86 in (b), with PAIR 5.252 and UNIT 1.036;
- s = 0.33 in (c).

s below 1 means the walk's shell and pairing energy at c_hw is too strong for the binding by about 10 to 15 per cent in
(a) and (b).

**By parity, for (b-Gb)** (mean |miss| / rms / signed):

- even-even: 1.79 / 2.41 / -1.03;
- odd A: 1.60 / 2.11 / -0.38;
- odd-odd: 1.64 / 2.08 / +0.62.

So even-even nuclei come out over-bound by 1 MeV and odd-odd ones under-bound. In b-Gb the chart's odd() and the BCS
blocking both carry the odd-even step, so it is counted twice. Dropping odd() (b'-Gb) balances the parities and lifts
rho to 0.847, but costs 0.22 MeV of mean miss.

**Where (b-Gb) wins and loses against the chart.**

- It wins:
  - at 82 (2.35 -> 1.30);
  - at N = 126 (signed -1.07 -> -0.20);
  - at A > 208 (2.23 -> 1.19, the largest gain);
  - at 150-190 (1.11 -> 1.03);
  - at 50 (2.70 -> 2.22; the signed miss +2.70 -> -1.00, so it now over-binds there).
- It loses:
  - in the light nuclei, 16-60 (2.10 -> 2.73, over-bound by 1 MeV), where the chart's `inner` works by hand;
  - at A < 16 (1.64 -> 2.38);
  - on half-lives (0.859 -> 0.776). Panel (e) of the svg shows that more beta-unstable nuclei are called stable
    (49 -> 85) and the beta-decayers' rank correlation drops to 0.726.

## Count of fitted numbers and put-ins

Shared by every walk-shell formula (on top of run 2208's count for the walk shells):

- **Run 2206's put-ins, about 9 numbers and 3 choices:**
  - r0 (R = 24 at A = 100), a = 2.4, D = 0.10, g_v/g_s = 0.8;
  - the isospin term 33/51;
  - the uniform-sphere Coulomb;
  - Strutinsky's gamma = 1.1 hw, hw100 = 0.018, order 6, and the continuum subtraction;
  - the numerical q < 0.8, l <= 15, nk 56;
  - control B's m = pi/4.
- **Run 2209's put-ins, 6:**
  - the shape family R(theta) with the volume kept;
  - the spherical Coulomb in the well;
  - the Myers-Swiatecki a_s, kappa_s and a_c;
  - the unit c = 490.7 MeV;
  - the basis cut 0.10 and lambda <= 16.
- **This run's put-ins, 5 (from memory, textbook):**
  - the average gap 12/sqrt(A);
  - the pairing window of width hw(A);
  - constant G by the average-gap method (or a constant gap);
  - blocking among the 3 levels nearest the Fermi level;
  - **the bound-levels cut, chosen post hoc.**

  The beta2 grid is a numerical choice.

By formula:

- **(b-Gb):**
  - fitted 3 (PAIR, UNIT, s); measured 2 (B(He-4), B(d));
  - the chart's non-shell put-ins stay: push ratio, odd ratio with 3 light links, one pair left out,
    BIT = 20 ln2 B(d), the counted pile pairs P(u), the spread S(k), the no-loss rule;
  - the chart's 6 hand-shell put-ins go;
  - in their place come about 20 walk-shell, deformation and pairing put-ins (above).
  - So it has **one more fitted number and more put-ins** than the chart. It is not "less stuff put in". It also keeps
    odd(), which now double-counts the odd-even step with the BCS blocking.
- **(a-Gb):**
  - fitted 6 (a_v, a_s, a_c, a_a, a_p, s); (a'-Gb) has 5, without a_p, at a cost of +0.02 MeV;
  - the textbook five forms, plus all the walk-shell put-ins above. It has no hand shells, no `inner`, no no-loss rule,
    and nothing of the chart's raster.
  - It misses by 1.71 / 2.44 with rho 0.825, or 1.73 / 2.47 with rho 0.843 without a_p.
- **(c):**
  - fitted 3; everything the chart puts in, plus all the walk-shell put-ins. It is the best on binding (1.56 / 2.00) but
    is the opposite of fewer put-ins.

## Slips

- **The first launch with 3 workers reached 1.1 GB.** I stopped it within a minute (my own processes only) and reran it
  with 2 workers at about 0.73 GB. With the load on the machine, the chart took 10 h (35688 s).
- **The first fit stage reached 0.72 GB** (BCS on 39k problems at once). I stopped it and reran it in chunks of 3000
  (0.5 GB peak).
- **The waiter that watched the fit stage never fired.** It used `pgrep -f`, which matched its own command line.
- **The pre-registered pairing (constant G over all window levels) failed in the heavy nuclei** (pseudo-continuum).
  The bound-levels variants (Gb, Db) were added after seeing it; they are marked post hoc everywhere. The headline
  binding win (b-Gb) uses that post hoc cut.
- **Harmless warnings.** NumPy printed a NaN-cast warning from the shapes whose smooth density is NaN or not positive.
  These are filtered out in the chunked code before BCS; no measured nucleus lacks E_micro.

## Limits

- The well is shallow at c_hw: the neutron Fermi levels of heavy nuclei sit 0.6 to 2 MeV below zero, not about 8.
  This is inherited from run 2206 and is the root of the continuum trouble.
- Plain BCS, with no Lipkin-Nogami, so pairing collapses at closed shells. No beta6 and no triaxiality; beta4 = 0 on the
  chart; the chart grid is coarse (no refinement).
- The pairing parameters are textbook, from memory: 12/sqrt(A), the hw(A) window, and blocking among 3 levels.
- Light nuclei go through the same well and Strutinsky sum. The direct fits (a) carry A < 16 at about 6 MeV mean miss.
- One round, as the rules ask. Not tried: refitting the well (D) for a deeper Fermi level; the tie unit; Lipkin-Nogami;
  a fit that drops odd() and keeps the bound cut and the constant gap at once on binding (b'-Db is that, at 2.02).

## NEW relative to earlier records

- **CRY-2032, CRY-2033 (run 2209):**
  - the first pairing in the walk's shell sum, and the first microscopic energies of odd-A and odd-odd nuclei (all
    2540, plus their neighbours);
  - with the bound cut, the even-even share deformed falls from 82% (90% on 2209's grid) to 52%, and magic nuclei are
    deformed in 2% of cases;
  - rare-earth and actinide gains fall from 13.9 / 9.1 to 6.3 / 5.1 MeV, while beta2 is kept at 0.279 / 0.231;
  - blocking gives an odd-even staggering of 0.4 to 1.2 MeV.
- **CRY-2021, CRY-2022 (run 2208, spherical walk shells replace the hand shells: 2.094 / 2.676, rho 0.795):**
  - deformation plus bound-level pairing takes the same replacement to 1.660 / 2.19 MeV. That is the first walk-shell
    formula below the chart's 1.687 / 2.213 on all 2540;
  - but rho falls to 0.776, below run 2208's 0.795;
  - A > 208 improves most (2.43 -> 1.19).
- **CRY-2019, CRY-2020 (run 2206):** the pseudo-continuum, already a limit there, turns out to decide the pairing.
  Constant-G pairing over it unbinds Th-U shapes.

## Files

- predictions.md; run.py (check, compute, set, fit).
- out.txt: out_check.txt, out_set.txt, compute.log and out_fit.txt joined.
- results.json, set_minima.json.
- nuclear_chart_candidate.svg (0.94 MB): the chart's five panels, with (b), (c) and (e) from b-Gb.
- **Big, not deliverables:** levels_chart.npz (54 MB, the stored levels of 3242 nuclei) and levels_set.npz (3.6 MB).
  They can be deleted; `run.py compute` rebuilds them (10 h at 2 workers).
