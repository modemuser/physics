# A1 `LabelledStep`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "labelled walker left right wire"`: 0 records holding at least half of those words.
- `.venv/bin/python scripts/seen.py "248 labels walk"`: 0 lines holding at least most of those words.
- `.venv/bin/python scripts/registry.py find "photon pair composite wire"`: 0 records holding at least half of those words.
- `.venv/bin/python scripts/seen.py "left chi right chi"`: 0 lines holding at least most of those words.
- Prior records read per `the reviewer-PROMPT.md`: CRY-213, CRY-253, CRY-590, CRY-620..623, CRY-666, CRY-812, CRY-827, CRY-831, CRY-832, CRY-838, CRY-859, CRY-945; lab notes of runs 1660, 1684, 1791, 1802, 1803.
- Free name check (`ls`): `sims/batch7/` and `notes/batch7/LabelledStep.md` did not exist.

## What is tested and why
1. Define the joint state space $\psi(x, w, a)$ with $x$ a lattice place (1D line or 3D cube lattice), $w \in \{0,\dots,15\}$ the 16 wires of the two-handed walk (8 L-wires, 8 R-wires; `lib60.py` in 1D, `lib03.py` in 3D), and $a \in \{0,\dots,247\}$ the 248 labels of E8 (240 roots + 8 Cartan wires).
2. **(a)** Test exact unitarity of the free step $U_0 = U_{\text{walk}} \otimes I_{248}$ in 1D ($N=32$ sites) and 3D ($12^3$ random momenta), and verify that every label moves as an independent massless left/right walker with the known eigenvalues $\pm 1, e^{\pm i w}, e^{\pm i\vartheta}, -e^{\pm i\vartheta}$.
3. **(b)** Classify all 248 labels by hand (L vs R wires) into matter (128), carriers (52 gauge roots + 8 Cartan wires), and Higgs-shaped (60 roots of $(10,6)$), separating what CRY-832/CRY-838 force from what is chosen.
4. **(c)** Work out both photon readings — (1) single walker with a Cartan wire label vs (2) composite pair $L \otimes \bar R$ of CRY-622 — and state their implications for Parts B and C.

## Predictions (written BEFORE running)
- **P1 (Unitarity & spectrum):** $U_0$ is unitary to $\le 10^{-14}$ in both 1D and 3D, commutes with every label projector $P_a$ identically ($0.0$), and has 248 identical copies of the 16-wire massless walk spectrum ($\pm 1$ flat, $e^{\pm i w}$ with $\cos w = \prod \cos(k_a/2)$, $e^{\pm i\vartheta}$ and $-e^{\pm i\vartheta}$ with $\cos 2\vartheta = \prod \cos k_a$).
- **P2 (Label split):** The 128 matter roots split uniquely (up to global $L \leftrightarrow R$ swap) into $M_+$ (64 roots, 4 copies of 16) on L-wires and $M_- = -M_+$ (64 roots) on R-wires. Specifically $e_L[i], e^c[i] \in M_+$ sit on L-wires and $-e_L[i], -e^c[i] \in M_-$ sit on R-wires. The remaining 120 labels (52 gauge roots, 60 $(10,6)$ roots, 8 Cartan wires) are closed under $\alpha \leftrightarrow -\alpha$ (Cartan wires are self-conjugate), so CRY-832 does NOT force them onto a single hand; putting vector carriers on the $S_8 = -1, \mathrm{Rev} = +1$ band (parity-even L+R) is a choice.
- **P3 (Two photon readings):** Option 1 (single walker with Cartan wire $H_Q$) fits the 248-state one-particle space directly and remains massless under A3's Higgs bracket, whereas Option 2 (composite $L \otimes \bar R$ of CRY-622) lives in the 2-walker sector, has no 3D mass intertwiner (CRY-631), and turns massive under a uniform A3 background on its constituents (as in CRY-666).

## Results (`sims/batch7/LabelledStep/run.py`, `results.json`)
- **(a) Free step:** 1D ($N=32$) unitarity error `0.0`; L/R off-block `0.0`; 1D band error `5.53e-16`; 3D ($12^3$ random momenta) `V_L` unitarity `8.88e-16`, `V_R` unitarity `6.66e-16`; conjugation relation $T_2 \overline{V_L(-k)} T_2^T = V_R(k)$ error `1.92e-15`. 10-step 1D Gaussian packet on $e_L[1]$ (L) and $-e^c[1]$ (R): norm drift `6.66e-16`, leak to the other 246 labels `0.0`, hand leak `0.0`. P1 confirmed.
- **(b) Partition of 248 labels (exact census):**
  - Matter (128 roots): `64` in $M_+$ (on L-wires) + `64` in $M_-$ (on R-wires).
  - Gauge (52 roots of $SO(10)\times SU(4)$): `6` gluons + `2` $W$ + `12` leptoquarks `(3,2)_{5/6}` + `20` remaining $SO(10)$ roots (`10 + \overline{10}`) + `12` room carriers of $SU(4)$.
  - Higgs-shaped $(10,6)$ (60 roots): `24` colourless weak doublets (`12` neutral, `12` charged) + `36` colour triplets.
  - Cartan wires: `8`.
  - Non-matter 120 labels are closed under negation (`non_matter_negation_closed = true`).
  - P2 confirmed. Note also: on `-e^{+-i\vartheta}` spin-1 modes, `S_8 = -1.0` both on-axis and off-axis (`q=[0.3,0.5,0.7]`), while `Rev = +1.0` on-axis (`q=[0.4,0,0]`) and `0.8743` off-axis.
- **(c) Two photon options:**
  - Option 1 (single Cartan-wire walker): fits directly in the 248-label state space; spin-1 band `-e^{\pm i\vartheta}` has exact $S_8 = -1$.
  - Option 2 (composite $L \otimes \bar R$): 3D single-factor intertwiner test $A V_L(k) = \overline{V_R(-k)}^{-1} A$ over 5 random momenta gives dimension `0` (smallest singular value `0.7818`), confirming CRY-631's obstruction (no 3D mass coupling for the composite pair).

## Slips and fixes
1. First run of `run.py` omitted `"Higgs_10_6"` from the `elif cls in (...)` list, reporting `higgs_60: 36` instead of `60`. Fixed immediately; second run reports `36 + 24 = 60`.
2. First run of Option 2 checked `conj(VR(+k))^{-1}` instead of `conj(VR(-k))^{-1}` (missing the momentum flip `-k` for the antiparticle in `lib1659.py`), erroneously finding dimension 1 (which was just $T_1$). Fixed to `-k`; gives dimension 0 (`0.7818`).

## Limits
- Exploration only (lead, not a result).
- Choice of which walk band carries the 8 Cartan wires and gauge roots is not forced by `U_0` or CRY-832.
- 3D check tested $12^3$ random momenta rather than full real-space evolution (done in D1).
