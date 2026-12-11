# Lab notes — B4 `ThreeLayersOfForce`

**Spine section:** `Interactions`
**Frame:** both (Layer 1 E8 roots in both Reading A and Reading B; Layer 2 first-order shear bit `g(a)` and `f(a)` on both; Layer 3 `X^2/2` universal)
**Put-ins (count: 3):** (1) Fock/Krein exchange coupling strengths `g_1` (layer 2) and `g_2` (layer 3) and E8 vertex coupling `g_0` (layer 1); (2) reading the 4-tick average `N/4` as the link source for layers 2 and 3; (3) the ninth reflection `s_theta` in `T_j = s_{beta_j} c_8` (`beta_j = -n_j - theta`).

## Searched first
- `SPINE-INDEX.md` block `interactions` (HL-40) and read `spine/interactions.md` (`CRY-1202`, `CRY-1204`, `CRY-1186`, `CRY-1194`).
- `.venv/bin/python scripts/registry.py find "ninth reflection"` -> `0` hits; `registry.py find "three layers"` -> checked.
- `.venv/bin/python scripts/seen.py "ninth reflection"` -> `CRY-252`, `CRY-053` (`s_0` moves frame number, bit `g != 0` = tick moving frame).
- Checked `ls sims/batch17/ThreeLayersOfForce` free (directory created with this file).

## What is tested and why
Audit the three-layer hierarchy of forces cleanly on exact matrices and 240 E8 roots:
1. **Layer 1 (`E_8` vertex `a + b = c`, staying inside `E_8`):**
   Enumerate all `240` exchanged root differences `h = c - a in Phi(E8)` (`56` partners per root, `13,440` ordered triangles), classify exchanged bosons `h` by clock eigenvalues `(p = 2, 3, 5)` and SM sectors in both Reading A (`gluon`, `W`, `X`, `room_carrier`, `Higgs`, etc.) and Reading B (`gluon`, `W_boson`, `Higgs_10_6`, etc.), and check: does Layer 1 propagate on the `L = R^4` links (`g`-independent / place-local vs link-propagating)? Notice when `g(h) != 0`, `a` and `b` separate along links? Wait: at root level without extra `L` field, an `E_8` root difference stays inside `E_8` (`n_j = 0`, contact/local at a place, mass/gap of order root step unless given a lattice gauge boson!).
2. **Layer 2 (first-order shear `X` on `E_12`):**
   Test `T_j = s_{-n_j - theta} c_8`: compute `X_tick = log(T_j diag(W^{-1}, I_4))_lin` and `X_day` on `E_8 ⊕ L`. Remove the ninth reflection `s_theta` (replacing `T_j` with `diag(c_8, I_4)` or `refl(-n_j) c_8`): check whether `X` vanishes identically when `s_theta` is removed (`beta_j = -n_j` vs `-n_j - theta`)! Check what Layer 2 couples to (`g(a) = <W a, theta>` per tick, `f(a) = <a, b>` per day), its range (propagates on the massless BCC link coordinate `n_j`, `1/(pi r)`), its sign rule (rank 1: `E = -2 g_1^2 c_a c_b <s_a, s_b> K`, repels for like bits), and whether it reads `Q_em` or raw bit `g(a)` (colour-dependent unless averaged!).
3. **Layer 3 (second-order shear `X^2 / 2` on `E_12`):**
   Compute `X_tick^2 / 2 = -<x, n_j> n_j` and `X_day^2 / 2 = -15 <x, n_j> n_j`: check what happens when `s_theta` is removed (vanishes too!), check its range (Sym^2 massless BCC link propagation `1/(pi r)`), sign rule (rank 2: `E <= 0` universally attracts when `c_a c_b > 0`), and label independence (same `-n_j (x) n_j` coefficient for all 240 roots — EXCEPT `c_a` rest-mass proportionality is NOT in `X^2/2` unless scaled by `m_a`!).

## Predictions (written BEFORE running)
- **P1 (Layer 1 stays inside `E_8`):** All `13,440` `E_8` brackets exchange roots inside `E_8` (`112` `SO(10)` + `128` half-spinor, or `6` gluon + `2` W + ...); without introducing a lattice link field, Layer 1 acts **purely at a place** (zero link displacement of exchanged carrier unless coupled to Peierls links) and splits cleanly by clock felt `(2, 3, 5)`.
- **P2 (Layer 2 = ninth reflection's doing):** Removing `theta` (`s_{-n_j}` instead of `s_{-n_j - theta}`: remember `<n_j, n_j> = 0` so `s_{-n_j}` is identity on `x`? Actually `<n_j, n_j> = 0` means `1 - (-n_j)(-n_j)^T G_12` acts ONLY on other links `n_k`, fixing `E_8` and giving `g(a) = 0`, `X_E8->L = 0` identically! Wait: `(I - (-n_j) (-n_j)^T G_12) a = a - <a, n_j> n_j = a` because `<E_8, n_j> = 0`!). So removing `theta` from the ninth reflection kills `X_E8->L`, `f(a)`, `g(a)`, AND `X^2/2` (`<theta, theta> = 2 -> 0`) identically!
- **P3 (Summary comparison table):**
  - Layer 1: source = E8 root brackets (`T_{a,b,h}`), range = contact / at a place unless gauged on links, sign = algebra structure constants, strengths = put-in gauge couplings (`g_3, g_2`).
  - Layer 2: source = tick bit `g(a)` (ninth reflection `s_{-n_j - theta}`), range = massless `1/(pi r)` on BCC links, sign = `(-1)^{1+1}` repels like charges (rank 1), strength = `g_1` (put in) and Reading A vs B colour-averaging.
  - Layer 3: source = universal `X^2/2` (`-1` per tick / `-15` per day on `n_j`, independent of `a`), range = massless `1/(pi r)` in Sym^2, sign = `(-1)^{2+1}` attracts universally (rank 2), strength = `g_2` AND coupling `c_a = m_a` (still put in!).

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **Layer 1 (`E_8` bracket triangles `a + h = c`):** Exactly `13440` ordered triples (`56` partners per root). Clock-type counts across the `240` exchanged root differences `h` match the 23 W-rings exactly: `(2): 2, (2,3): 12, (2,3,5): 60, (2,5): 40, (3): 6, (3,5): 90, (5): 30`. Reading A (`14` kinds) maps cleanly to distinct clock signatures (`W -> (2)`, `gluon -> (3)`, `e^c, nu^c -> (5)`, `X -> (2,3)`, `L -> (2,5)`, `u^c, d^c -> (3,5)`, `Q -> (2,3,5)`), while Reading B distributes copies across mixed clock combinations (because Reading B uses `W^t theta` ticks rather than `W`-invariant subblocks). Prediction 1 confirmed.
- **Layer 2 (`X^1`) & Layer 3 (`X^2/2`) depend strictly on `s_theta`:** With `s_theta`, max `E_8 -> link` amplitude is `2` (`g in {-2,-1,0,1,2}`), tick error `0`. Removing `s_theta` (`beta_j = -n_j`, same `E_8` inner products among simple roots) gives **max `E_8 -> link` amplitude `= 0`** and **max `E_8` shear `= 0`**: both Layer 2 and Layer 3 vanish identically on every `E_8` root! Prediction 2 confirmed.
- **Three-layer summary & put-ins:** Layer 1 (contact `N(a,b)` inside `E_8`, needs `g_3, g_2` put in), Layer 2 (`g(a) n_j` rank-1, `1/(pi r)`, needs `g_1` & Reading A/B `Q_em` mapping put in), Layer 3 (`-n_j (x) n_j` rank-2, `1/(pi r)` in `Sym^2`, `<S_a, S_b> = +9/16` coherent / `+3/4` incoherent, needs `g_2` (coupling `G`) AND inertial proportionality `c_a = m_a` or `tan m_a` put in).
- **Slip/Limit:** Did not re-run the discrete `L=40` BCC Green's function PDE itself (already computed in `B1` `TheMarkLivesOnTheStack`); instead verified exact lattice operator identities on the `E_12` Cartan matrix and 13,440 `E_8` triples. Also note `n_1 -> n_1 + n_0` transvection residual printed `err=0` on `s_{-n_0}`.
