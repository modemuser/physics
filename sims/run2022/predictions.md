# Predictions for `sims/run2022` (Fast `10`-vs-`5bar` Plain `5-2` Inversion Probe on `tick_frame_label`)

Written BEFORE creating or running `sims/run2022/run.py`.

## Search done first
- `.venv/bin/python scripts/registry.py find tick_frame_label 5-2` and `.venv/bin/python scripts/seen.py tick_frame_label 5-2`: found `CRY-1779` (`run2012`), `CRY-1778` (`run2015`), `CRY-1777` (`run2016`), `CRY-1780` (`run2020`).
- `.venv/bin/python scripts/registry.py find 10-vs-5bar seesaw` and `.venv/bin/python scripts/seen.py 10-vs-5bar seesaw`: found `CRY-1780` (`run2020`, `old_label` `(E18, E25, E38, E38)` + `h_O` + Copy-4 seesaw: `1.176x` on 9 fermion masses alone, `2.927x` PDG / `2.948x` MZ_MEM wall once CKM is included, due to shared left-hand `D_10` locking `m_c/m_u` against `|V_us|`).
- Inspected `SPINE-INDEX.md` section `A mass joins left to right` (HL-76), `src/python/physics/labels.py`, `sims/run2015/run.py`, and `sims/run2020/run.py`.

## Setup tested
- Labelling: `tick_frame_label` Plain `5-2` across all 10 joining pairs `P` in `{1,2,3,4,X}` (with `Pc` = remaining 3 places, `Pc_pairs` = 3 pairs inside `Pc`), with `L^0` paired with `5bar` (`v(h)` on neutral Higgs slot).
- Operators: `I`, `K8inv`, `Q18_skew`, `13_J13` (Hermitian pairing `h_O(a,b) = <a, O b> + i <a, O J b>` or `Q13_J13`).
- Variants:
  1. `strict_noseesaw`: `3x3` `up`, `3x3` `dn_strict`, `3x3` `lep_strict`, no seesaw.
  2. `wide_noseesaw`: `3x3` `up`, `3x4` `dn_wide`, `3x4` `lep_wide` (`v(h)=1` and `v(L0)=S^(5bar)`).
  3. `strict_Pseesaw`: `5x5 -> 3x3` `P`-seesaw on `up` (`M_{Pc,Pc} - xi_4 M_{Pc,P} M_{P,P}^{-1} M_{P,Pc}`), `3x3` `dn_strict`/`lep_strict`.
  4. `wide_Pseesaw`: `5x5 -> 3x3` `P`-seesaw on `up`, `3x4` `dn_wide`/`lep_wide` (`v(h)=1` and `v(L0)=S^(5bar)`).
- Targets: PDG 2026 & MZ_MEM 9 fermion masses + PDG CKM (`|V_us|, |V_cb|, |V_ub|, |J_CKM|`), scored by `all13` (`max(ew9, eckm)`) and `all12` (`max(masses8, eckm)`).

## Quantitative predictions
- **P1 (`strict_noseesaw` fails badly):** Because `3x3` `up` has zero diagonal (`M_u[i,i]=0`), `s0 << s1 << s2` gives two heavy singular values both `~ O(s1 * s2)`, locking `m_t / m_c` to `O(1..10)` rather than `~277`; and `dn_strict`/`lep_strict` are anti-diagonal so `S^{(10)}` and `S^{(5bar)}` cancel in `m_{e,i}/m_{d,i}`. Predict `strict_noseesaw` stays `> 5x` on both `ew9` and `all13`.
- **P2 (`wide_Pseesaw` vs `2.93x` wall):** Adding `P`-seesaw on `up` fills the `M_u` diagonal (breaking the `m_t/m_c` lock), and `wide` `3x4` `dn`/`lep` adds a `P`-column mixing `D_L` and splitting `m_e/m_d`. Predict `wide_Pseesaw` will beat `strict_noseesaw` and reach `< 4x` on `all13`. We do NOT know beforehand whether it beats `old_label`'s `2.93x` wall (it may drop to `1.5x..2.5x`, or hit a new wall if diagonal seesaw terms still tie `m_c/m_u` to `|V_us|`, or if `m_e/m_d` cannot span `10x`).
- **P3 (Asymmetric `10`-vs-`5bar` exponents):** On top solutions, `10`-plet total span `ln(S_max^{(10)} / S_min^{(10)}) / ln(lambda_38)` will be `~20..35`, significantly larger than the `5bar`-plet span.
- **P4 (Exact `tilde{g}_8` Tits invariance):** On the top winners re-evaluated at 70-dps `mpmath`, `standard` and `bipartite_g8_tits` (with full `g8_eta` signs and `E_W` row alignment) will agree to `< 1e-45` on all 9 masses and all 4 CKM observables.
