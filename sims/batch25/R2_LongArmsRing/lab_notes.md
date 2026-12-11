# R2 Long arm's ring: lab notes

Prediction before run:
- In E12 (`Physics/SpaceTime/LongArmRing.lean`), `H12 = reflSimpleN C12 1 * (reflSimpleN C12 0 * reflSimpleN C12 2) * wordMat C12 [4..11]` has matrix order 18 (`H12_order_18`) while acting by cyclic shifts of length 9 on `epsQ 12 a` (`H12_shifts_eps`).
- Lifting `C4 = s_theta s_8 s_7` into E12 keeps order 4, commutes with nothing in `H12` (`H12` mixes E8 node 4/5 with arm nodes 9..12 whereas `C4_12` preserves E8).

Observed output (run after patching `arm = S12[k] @ arm` and `H12_order == 18`):
- `H12_order`: 18 (`H12^9 != I`), while `C4_12_order`: 4.
- `commute`: `false` (`H12 @ C4_12 != C4_12 @ H12`).
- `H12` maps E8 simple roots `[1, 2, 3, 6, 7, 8]` back into E8 (nodes 4 and 5 spill onto arm coordinate 9/10..12 via `arm12All`), whereas `C4_12` keeps all 8 simple roots `[1..8]` inside E8.
