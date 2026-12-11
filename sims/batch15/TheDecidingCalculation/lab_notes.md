# B5 TheDecidingCalculation: pre-registered lab notes

## Searched first
- `scripts/registry.py find "chirality" "singlet"` / `scripts/seen.py "integrate out" "light"`: `CRY-1157` (B4 TheFiftyFive), `CRY-1154` (B1 WhatBreaksTheClockOfFive), `CRY-1155` (B2 TheLadderOnTheTriple), `CRY-1156` (B3 TheExchangeSign).
- Read: `sims/batch14/TheFiftyFive/run.py`, `sims/batch14/TheExchangeSign/run.py`, `notes/batch14/SUMMARY.md` ("The one calculation that would decide"), `notes/batch15/QUEUE.md`.

## Tested
In the 120 distinct roots (`100` matter + `40` Higgs sharing `20 L`, plus the `-100` mirror roots = `200` fermion states, plus the `8` safe SM singlets from Batch 14 B4), with the walk convention (two hands distinct, Setting B2(b)):
1. Compute all E8 cubic brackets `a + b + h = 0` with VEVs on:
   - (i) fixed link `{3,4}` (`L^0_{34}`, `Lbar^0_{34}`), plus triangle `{0,1,2}` (`Lbar^0_{tri}`) for up-type,
   - (ii) each of the `8` safe SM singlets (and check which of the `8` are `W_7^4`-invariant vs cross-pair!).
   - (iii) also test `W_7^4`-invariant combinations of the safe singlets and the Batch 14 B1 `81`-root `W_7`-invariant set vs the `45 + 55` place split.
2. Integrate out all states receiving an `O(1)` first-order mass (block `H` via exact Schur complement `M_eff = M_LL - M_LH M_HH^{-1} M_HL` or exact singular values as functions of `v_34`, `v_tri`, `v_S`).
3. Check the three pass/fail criteria from Batch 14 Summary:
   - Criterion 1 (Anomaly): Do all `55` (and `-55`) states decouple at `O(1)`, leaving strictly the `45` (`3 x 15`) anomaly-free light modes?
   - Criterion 2 (Splitting): Does `M_down != M_lept` arise at tree/Schur level?
   - Criterion 3 (Hierarchy): Does a generation hierarchy beyond `58.76` appear?

## Predictions (written BEFORE running)
1. **Two of the 8 safe singlets are `W_7^4`-invariant (`r_{3,4}`, `r_{4,3}`), and 6 break `{0,1,2}` symmetry:** From Batch 14 B4, `r_{3,4}` and `r_{4,3}` only involve `{3,4}`, while the other 6 are cross-pair scalars (`X` or room carriers) that mix `{0,1,2}` with `{3,4}` or break `SU(3)_triple`.
2. **Decoupling of the `55`:** Switching on `{3,4}` Higgs (`L^0_{34}`, `Lbar^0_{34}`) alone leaves `64` anomalous states massless (Batch 14 B4). Adding `r_{3,4}` / `r_{4,3}` (or all `8` safe singlets) pairs the remaining states of `55` with `-55` WITHOUT touching the `45`, so the light `45` (`3 x 15`) is anomaly-free (`0` anomalous light modes)!
3. **Splitting `M_down != M_lept` and hierarchy:** Because `r_{3,4}` and `r_{4,3}` do NOT touch any root in `45` (by definition of "safe singlet": zero triples `(45, anything, safe_singlet)`!), and `{3,4}` Higgs only pairs `(Q, d^c)` and `(e^c, L)` diagonal within the `45` (and `Q(3), Q(4)` with `d^c(3,4)` inside the `55`!), integrating out the `55` via Schur complement `M_LH M_HH^{-1} M_HL` can ONLY shift `M_eff` on the `45` if `M_LH` couples `45` to `55` via `{3,4}` Higgs! Let's check whether `{3,4}` Higgs has ANY cross-coupling between `45` and `55`!
   - Specifically: in `45`, `Q_p` (`p in {0,1,2}`), `d^c_{qr}` (`q,r in {0,1,2}`), `L_{qr}` (`q,r in {0,1,2}`) couple to `h_{34}` to give `45 <-> 45` ONLY (because if `a in {0,1,2}` and `h = {3,4}`, the third root `b` has `SET[b] <= {0,1,2}`, hence is in `45`!). What about `h_{34}` coupling `u^c_p` or `Q_p` (`p in {0,1,2}`)? No! Up-type `h_{34}` only couples `{3}` and `{4}`!
   - Therefore I PREDICT that `{3,4}` + safe singlets gives `M_LH = 0` between `45` and `55`, so `M_down = M_lept = |c_34| I_3` STAYS locked (FAILING Criteria 2 and 3, while PASSING Criterion 1 for decoupling the `55`) — unless a safe singlet or triangle Higgs mixes `45` with `55`!
