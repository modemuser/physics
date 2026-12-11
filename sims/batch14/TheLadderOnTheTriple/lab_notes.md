# B2 TheLadderOnTheTriple

Date: 4 Dec 2026. Frame: Reading A (the tick's frame, triple `{0, 1, 2}` cycled by `W_7^4 = (0 1 2)`, fixed pair `{3, 4}`).
Put-ins: Reading A dictionary (`CRY-1049`), Frenkel-Kac cocycle (`run 1871`), `W_7^4`-invariance of the Higgs VEVs on `{0, 1, 2}` and `{3, 4}`.

## Searched first
Ran `.venv/bin/python scripts/registry.py find ladder triple circulant lepton` and `.venv/bin/python scripts/seen.py ladder triple circulant lepton` (`CRY-1112`, `CRY-1114`, `CRY-843`, `spine/lepton-masses.md`).

## Predictions (written BEFORE running)
1. **(a) Most general `W_7^4`-invariant mass matrices on `Gen_q` (`{0, 1, 2}`)**:
   - The `W_7^4`-invariant link orbits available to `Gen_q` (`10` at `q`, `5bar` on `{0,1,2} \ {q}`) are:
     (i) the **fixed link `{3, 4}`** (`1` complex parameter `c_34` — only `|c_34|` matters for `down/lept`, irrelevant phase),
     (ii) the **triangle `{0, 1, 2}`** (`W_7^4`-invariant VEV `v_{01} = v_{12} = v_{20} = c_tri`: `1` complex parameter `c_tri`),
     (iii) the two **cross stars** `{03, 13, 23}` (`c_3`) and `{04, 14, 24}` (`c_4`). Wait: do the cross stars couple `Gen_q` (`10` on `{0,1,2}` and `5bar` on pairs inside `{0,1,2}`)? NO! Look at `run 1871`:
     - Up-type `(Q_p, u^c_q)` inside `{0,1,2}` uses links on `{p, q} subset {0,1,2}`, so ONLY the **triangle `{0, 1, 2}`** couples `Q_{0,1,2}` to `u^c_{0,1,2}`! (`{3, 4}` and cross-stars do NOT join `{0,1,2}` to `{0,1,2}` in up-type!)
     - Down-type & charged lepton `(ten_p, 5bar_{qr})` inside `{0,1,2}` uses links on `{s, t}` disjoint from `{p, q, r} = {0, 1, 2}`, so ONLY the **fixed link `{3, 4}`** joins `10` at `{0,1,2}` to `5bar` inside `{0,1,2}`! (Links inside `{0,1,2}` and cross-stars join `{0,1,2}` to `5bar`s meeting `{3,4}`, outside `Gen_q`!)
   - Therefore, restricted strictly to the three generations `Gen_0, Gen_1, Gen_2`:
     - **Up-type `3 x 3` matrix** (`c_tri` only!): `1` strength `|c_tri|`, `0` free phases (after `SU(5)` gauge/Frenkel-Kac rephasing, `M_up` is antisymmetric `3 x 3` circulant `c_tri (P - P^{-1})` up to rephasing -> spectrum `sqrt(3) |c_tri|, sqrt(3) |c_tri|, 0`)!
     - **Down-type and lepton `3 x 3` matrices** (`c_34` only!): `1` strength `|c_34|`, `0` free phases -> `M_down = M_lept = |c_34| * I_3` (up to unitary basis) -> spectrum `(|c_34|, |c_34|, |c_34|)` (all three equal!).
   - What if we include the **off-triple `5bar`s** or **higher-order / effective operators** invariant under `W_7^4` (so `M` is ANY `3 x 3` matrix commuting with the 3-cycle `P = (0 1 2)`)?
     A general `3 x 3` circulant `c_0 I + c_1 P + c_2 P^{-1}` has **3 complex parameters** (`c_0, c_1, c_2`); if Hermitian / real-symmetric-phase-circulant (`1 + (u P + conj(u) P^{-1})/sqrt(2)` as in `spine/lepton-masses.md`), it has `1` overall scale, `1` amplitude `A`, and `1` phase `delta`.
2. **(b) Structural relations**:
   - At the E8 bracket level on `Gen_{0,1,2}`: **`down = lepton` identically** (both come from `L^0_{3,4}` on `{3,4}` with identical singular values `(|c_34|, |c_34|, |c_34|)`), and **one up-type generation is massless** `(0, sqrt(3) |c_tri|, sqrt(3) |c_tri|)`! No circulant phase `delta` appears in `M_down` or `M_lept` at tree level (`c_tri` gives no `10 5bar` term inside `Gen_q`, and `{3,4}` gives only `I_3`).
3. **(c) Pre-registered candidate list for `(d, s, b)` and `(u, c, t)` guide (LISTED AND COUNTED BEFORE ANY NUMBER IS FETCHED)**:
   We test the Koide circulant form `sqrt(m_k) = M_0 (1 + A cos(delta + 2 pi k / 3))` (from `spine/lepton-masses.md`) at the **lepton phase `delta = 2/9`**, with `A` as the **one extra parameter** (total candidates: **5** candidate amplitudes / forms for `(d, s, b)` and `(u, c, t)` combined, counted before fetching PDG values):
   - Candidate 1: `delta = 2/9`, `A = sqrt(2)` (pure lepton balanced Koide, `Q = 2/3`) -> gives ratios `m_2/m_1 = 206.77`, `m_3/m_2 = 16.818`.
   - Candidate 2: `delta = 2/9`, `A` free (1 extra parameter `A` fitted to `m_b / m_s` for down quarks, predicting `m_s / m_d`, OR `m_t / m_c` for up quarks, predicting `m_c / m_u`).
   - Candidate 3: `delta = 2/9`, `A = sqrt(3)` or `A = 2` (exact integer/square-root tower amplitudes `sqrt(3)` from triangle norm, `2` from `2*omega` or `dim(2)`).
   - Candidate 4: `delta = 2/9`, `A = 1/sqrt(2)` (half lepton amplitude).
   - Candidate 5: `delta_q` from `2/9` scaled by `1/3` (`2/27`, as noted in `CRY-1112` open) with `A` free (`1` extra parameter).
   Let's check measured PDG masses (from `sims/run1870/results.json` or PDG REST / memory if offline) ONLY AFTER writing this candidate list!
