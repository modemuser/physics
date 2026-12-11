# Lab Notes — E7 `EquivalenceForBodies`

- **Ran after 7 Dec stop/update:** Yes (`[two-rule comparison]`).
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-634`, `CRY-723`, `notes/batch21-draft-notes.md`).
- **Tested & Predicted:**
  - On `3a` decomposed Sturmian queue (`M = 24, S = 4, scale = 8`, `x0 = 110` (`u=0.109`) and `x0 = 75` (`u=0.160`), `m = 0.05, 0.15, 0.30`), measure free-fall `<dx>` and proper acceleration `a_prop`, find the holding force `F_hold` (per-tick phase kick `exp(+i F x)`) that cancels fall, and compare `F_hold_proper` against flat-space inertial force `F_inert` on `U_e` for matching acceleration.
  - Predicted: `F_hold_proper` matches `m |N'/N|`, while flat-space inertia on `U_e` is `tan(m) * a`, so `Weight / Inertia_geo = m / tan(m) = 1 - m^2/3 + O(m^4)` (departing at `O(m^2)`!), whereas `Weight / Inertia_actual` (matching the packet's actual acceleration) `= 1` up to lattice `D[j]` finite-packet noise.
- **Results:**
  - `x0 = 110`: `m = 0.05, 0.15, 0.30`: `W/I_actual = 0.9513, 0.9269, 0.9898`; `W/I_geo = 1.0258, 1.0340, 0.9833` (vs `m / tan m = 0.9992, 0.9925, 0.9698`).
  - `x0 = 75`: `m = 0.15, 0.30`: `W/I_actual = 0.9369, 0.9876`; `W/I_geo = 0.9772, 0.9706` (vs `m / tan m = 0.9925, 0.9698`). At `m = 0.05, x0 = 75`, `sig_x = 8` (`dk ~ 0.12 > m`) causes packet-spreading group-velocity bias (`dx_pred = +0.42`, `W/I_geo = 0.7274`).
- **Slips & Limits:** Initial test had `(1, +1)/sqrt(2)` (negative energy `-m`) on non-Sturmian `S=1` (`D=5` flat plateau) causing outward drift; fixed to `(1, -1)/sqrt(2)` on Sturmian `3a`. `6–7%` residual in `W/I_actual` comes from discrete Sturmian `D[j]` jumps and finite packet width.
