# G1 — TheLadderThroughTheHinge (pre-run prediction)

## Hypothesis & Pre-Run Prediction (written BEFORE running)
Using the PDG 2026 fermion masses cached in [pdg_raw.json](file://<local-path>):
- Charged leptons: `e = 0.51099895069 MeV`, `mu = 105.6583755 MeV`, `tau = 1776.932465 +- 0.0876 MeV`, giving `ln(mu/e) = 5.331599`, `ln(tau/mu) = 2.822433 +- 4.93e-5`, and gap ratio `R2 / R1 = 0.529378 +- 9.3e-6`.
- Test exponential ladder `m_k proportional to exp(c * n_k)` with ONE constant `c` per fermion kind and `n_k` drawn from E8's own small-integer sets:
  1. Rungs `(1, 3, 5)` (`ratio = 1.000`).
  2. Return times `(10, 9, 8)` (`ratio = 1.000`).
  3. All `C(8, 3) = 56` ordered triples from E8 exponents `{1, 7, 11, 13, 17, 19, 23, 29}` (best ratio `10/18 = 0.5556` from `(1, 19, 29)` -> `4.95%` off!).
  4. E8 level / frame integers (`W`-ring lengths `{2, 3, 5, 6, 10, 15, 30}`, E8 non-empty/empty counts per ring, COXETER day `0..30`, `C(n, 3)` small integer triples in `0..30`).

**Prediction BEFORE running:**
- Consistent with `run 1877` (`CRY-1170`) and Batch 17 (`CRY-1253`), **NONE** of the fixed E8 canonical triples (`(1, 3, 5)`, `(10, 9, 8)`, or the `56` triples of E8 exponents) will match the PDG 2026 charged-lepton mass ratios within PDG errors (`|Δ R2/R1| <= 9.3e-6`, `0.0018%`).
- Allowing arbitrary small integers `0 <= n_1 < n_2 < n_3 <= 30`, the closest Farey rational to `0.5293783` with gap `d_1 <= 29` is `9 / 17 = 0.5294118` (e.g. `(1, 18, 27)` or `(0, 17, 26)`), which STILL lies **`+3.5 sigma`** outside PDG 2026's tau error bar (predicting `m_tau ~ 1777.25 MeV` vs `1776.93 +- 0.09 MeV`). Under a **100,000-trial random Monte Carlo null** over small-integer triples `0 <= n_1 < n_2 < n_3 <= 30`, exact PDG hits will be `~0` (`<= 1e-4`), while loose `<= 1%` or `<= 5%` near-misses will occur frequently by chance (failing statistical significance).
- Check whether `c_lepton = 5.3316 / 17 = 0.313623` matches any named hinge scale (`ln(rho_n) = 0.162..0.281`, `2*pi/30 = 0.20944`, `2*phi` at any ring height): predicted **no exact match** for `(17, 9)`, while `c` around `ln(rho_inf) = 0.2812` gives `5.3316 / 0.2812 = 18.96 -> 19` (`10/19 = 0.5263`, Batch 17's `(19, 10)` miss at `-1%`!).
- Transfer to down (`d, s, b`) and up (`u, c, t`) quarks with the same lepton triple `(n_1, n_2, n_3)`: predicted to fail badly because `ln(s/d) = 2.984, ln(b/s) = 3.808` (`R2/R1 = 1.276`) and `ln(c/u) = 6.379, ln(t/c) = 4.910` (`R2/R1 = 0.770`) have completely different gap ratios from leptons (`0.529`).
