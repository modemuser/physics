# Run 1926: does sqrt(m_k) = A (1 + r cos(delta + 2 pi k/3)) fit the quarks and the neutrinos?

**new:** the exact inversion of the lepton form for the up- and down-type quarks (r^2, delta, Q with Monte Carlo errors) in six variants of scheme and running (as quoted; run to M_Z with 1-loop and 2-loop QCD; top pole or MS-bar), the 54 pre-named (r^2, delta) pairs scored per kind, the neutrinos' mass-squared differences against the form (normal ordering, r = sqrt2: one prediction R = dm21^2/dm32^2), and the fourth copy at the centre A^2 for each kind. All comparisons with measured masses are GUIDES, not results.

**reproduced:** the lepton form: r^2 = 1.99999 +- 0.00003, delta = 0.222225 +- 0.000006 from e, mu, tau (CRY-843, CRY-664 Lean for Q = 2/3 at every delta); with r^2 = 2 forced, delta = 2/9 sits some 450 standard deviations from the muon-to-electron ratio (the earlier "about 440"), best forced fit 24 sigma overall.

## Searched first
`registry.py find quark Koide` (183 records) and `seen.py quark koide phase` (458 lines). On file: CRY-1141 (run 1874: with sqrt m linear in a root, every kind has Koide's form with the SAME amplitude and phase and only its own offset; forced relations fail against measured masses), CRY-1112 (no rational reading of a ring of three is Koide-balanced; no phase from the shares fits the quarks), CRY-1257 (guide, after the fact: shares give 2/9 only if r = sqrt(omega/alpha)), CRY-1469/run 1913 (the remainder as a height: degenerate for the quarks as angles; with r = sqrt2 and delta0 fitted to m2/m1, up 0.2899 and down 0.524 and the other ratio wrong by a factor 10), CRY-849 (quark mixing lead, masses held), CRY-360 (static Koide functional of the crystal in [1/3, 0.39]), CRY-725, CRY-728 (Koide's 1/2 hop share). Earlier quark attempts therefore all missed. Not found on file: the exact (r^2, delta) of the two quark kinds with errors and running, nor the neutrino test of the form.

## Data (PDG service, plain GET, cached in pdg/; MeV)
e 0.51099895069(16), mu 105.6583755(23), tau 1776.932(86) pole. u 2.16(7), d 4.70(7), s 92.9(7) MS-bar 2 GeV; c 1272.9(4.5) MS-bar m_c(m_c); b 4186(6) MS-bar m_b(m_b); t 172 603.6(272) direct (Q007TP, pole-like) and 162 500(1830) from cross sections (Q007TP2; I READ it as an MS-bar-like m_t(m_t): the node does not say so, a slip risk). Neutrinos S067: dm21^2 = 7.596(17)e-5, dm32^2 = 2.4448(23)e-3 eV^2 (normal entry).
Running (my own, QCD only): a = alpha_s/pi, da/dln mu^2 = -a^2 (b0 + b1 a), dm/dln mu^2 = -m a (g0 + g1 a), b0 = (11 - 2 nf/3)/4, b1 = (102 - 38 nf/3)/16, g0 = 1, g1 = (202/3 - 20 nf/9)/16 (b1 = g1 = 0 for 1-loop); thresholds at 1.27 and 4.18 GeV, alpha_s continuous (no matching terms), alpha_s(M_Z) = 0.1180 put in from memory (varied by +-0.0009: moves r^2 by 0.003, delta by 0.0003). Factors m(M_Z)/m(mu0), 2-loop: m(2 GeV) 0.590, m_c 0.517, m_b 0.691, m_t(m_t) 1.048. Leptons not run (QED running neglected).

## Predictions (written before running; held / failed after each)
1. leptons reproduce: held.
2. down and up have r^2 far from 2 (guess 2.4 and 3.1): held (as quoted: 2.391, 3.093; Q = 0.7318, 0.8488). Running does not restore 2/3.
3. no named pair within 3 sigma: held (best chi 17.6 sigma down, 123 sigma up).
4. r = sqrt2 forced fails: held (down 93 to 116 sigma, up 223 to 278 sigma, best delta).
5. neutrino delta = 2/9 gives R ~ 4e-3, not 0.031: held (R = 0.00355).
6. fourth lepton at ~314 MeV: held (313.85).
7. delta moves O(10 per cent) with running: PARTLY FAILED: down 0.1096 -> 0.1006 (8 per cent), but up 0.0745 -> 0.0531 (29 per cent, partly the top scheme); r^2 moves by +0.09 (down), +0.2 (up) as predicted.

## Results (out.txt, results.json)
Exact inversion (all-positive roots; MC errors over the quoted masses are small and are NOT the real uncertainty: the scheme spread is 10 to 100 times larger):
| kind | as quoted (mixed scales, top pole) | all at M_Z, 2-loop, top run | spread over 6 variants |
|---|---|---|---|
| lepton | r^2 1.99999(3), delta 0.222225(6), Q 0.666665(5) | same | none |
| down (d, s, b) | r^2 2.391(4), delta 0.1096(6), Q 0.7318(7) | r^2 2.480(4), delta 0.1006(6), Q 0.7467(6) | r^2 2.39 to 2.48, delta 0.1006 to 0.1096 |
| up (u, c, t) | r^2 3.093(2), delta 0.0745(2), Q 0.8488(3) | r^2 3.311(4), delta 0.0531(3), Q 0.8852(6) | r^2 3.07 to 3.31, delta 0.053 to 0.077 |
(Top as MS-bar 162.5 and as quoted: r^2 3.070, delta 0.0769, Q 0.8449.)
Sign patterns (a square root may be negative in the form): none brings r^2 to 2 for a quark (down 2.94 to 7.2, up 3.16 to 5.3).
Pre-named pairs (54 per kind; chi = joint distance of the two log mass ratios in MC sigma, best equivalent assignment): down best (r^2 6, delta 4/27) 17.6 sigma (as quoted), 28 sigma (M_Z); in plain terms ratios 18.0, 39.0 against measured 19.8, 45.1 for (6, 4/25) by log miss: 9 to 13 per cent off, not a hit; up best 123 to 162 sigma, ratios off by a factor 3 in m_c/m_u. With r^2 = 2: all chi above 90 sigma. No pre-named pair fits a quark kind. Fitted delta against pre-named delta alone (ignoring r): down 8/81 = 0.0988: +17.8 sigma (as quoted), +3.4 sigma (M_Z, 2-loop); up 2/27 = 0.0741: +2.7 sigma (as quoted), -64 sigma (M_Z). These are single-delta near-hits among nine candidates, in kinds whose r^2 is not any named value; flip with the scheme; NOT hits (r^2 = 2.48 and 3.3 stay 100 to 700 sigma from 2). Nearest (r^2, delta) pair is 19 per cent (down) and 35 to 56 per cent (up) away.
Neutrinos (r = sqrt2, normal ordering, R = 0.03107(75) measured): all nine named delta fail, R_pred 0.0002 to 0.0046, 35 to 41 sigma low (2/9: 0.00355, masses 1.4e-5, 2.9e-3, 49.5e-3 eV, sum 0.0525 eV, which is below the 0.0587 eV minimum the measured dm^2 allow: inconsistent). After the fact: R fits at delta = 0.4808 +- 0.0033 (2.16 x 2/9; no named value within 20 sigma), masses 0.369, 8.72, 50.2 meV, sum 0.0593 eV (below a cosmological bound of ~0.12 eV, and ~0.07 eV in some analyses, both from memory: not discriminating). That solution has the lightest square root NEGATIVE (+,-,+); with all-positive roots the neutrino Koide Q is at most 0.585 (r^2 <= 1.51) for every lightest mass, so r = sqrt2 needs the sign. A one-parameter fit to one datum (R): not a test.
Fourth copy at the centre (sqrt m_4 = A, m_4 = A^2 = (sum sqrt m / 3)^2): leptons 313.85(1) MeV; down 650 MeV (as quoted) or 439 MeV (M_Z); up 22.8 GeV or 21.5 GeV. A charged lepton of 314 MeV is excluded by observation (a charged lepton is seen to at least tens of GeV, from memory; no fourth was seen in the Z width or in the PDG's count of light neutrino types 2.996(7), which concerns neutrinos). The fourth copy of the framework is the copy fixed by the family cycle with a different B-L (CRY-360) and, at E12, the link along the level (CRY-1512): not a third generation's partner; it need not be a charged lepton at all, nor a particle on shell. Lead only, after the fact, no mechanism: 313.85 MeV is within 0.35 per cent of m_p/3 = 312.8 MeV; no weight.

## Paragraph
Only the charged leptons fit the form with machine numbers (r^2 = 2, delta = 2/9) at five digits, and the pre-named (r^2, delta) pairs fail for both quark kinds: Koide's Q is 0.73 to 0.75 for down and 0.85 to 0.89 for up, so r^2 = 2.4 to 2.5 and 3.1 to 3.3, not a named value, in every scheme variant. The quark delta (0.10 and 0.05 to 0.08) are sensitive to scheme and running at the 10 to 30 per cent level, and a one-of-nine hit of delta alone appears or vanishes with the scheme. The neutrinos fail the 2/9 form by 35 sigma in R. The form is a two-parameter family for each kind and (r, delta) always solves the two ratios, so the quark values are simply the numbers needed; there is no evidence they are machine numbers.

## Slips and limits
- First draft of the notes listed delta candidates clumsily; the list used is the nine in the script (2/9, 2/27, 4/27, 2/81, 8/81, 56/225, 6/25, 1/4, 4/25) and r^2 in {2, 6, 2/3, 4/3, 2/9, 8/9}: fixed before any fit.
- The first lepton scan with r = sqrt2 forced used a grid too coarse for the 2e-8 precision; replaced by a refinement. The first neutrino Q check showed my own mistake: Koide's Q = 2/3 holds for signed roots; the mass Q of a solution with a negative root is not 2/3 (0.52).
- Running is crude (QCD only, no threshold matching, alpha_s from memory, top MS-bar taken from PDG's cross-section node); a published table was not in the repo. Quark masses carry the scheme choice; the Monte Carlo errors cover the quoted masses only. Leptons were not run in QED.
- Neutrino dm^2 are from PDG S067; ordering assumed normal; cosmological bounds and the charged-lepton exclusion are from memory.
- Sigma values for the quark masses are over the quoted errors only; with the scheme spread no named pair is within reach either.
- Multiple trials: 54 pairs x 2 kinds x 2 variants; the nearest near-hits are not significant.
