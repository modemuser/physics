# Predictions for Run 2025 (Intermediate Carrier Modems Projected into E38)

Written BEFORE creating or running `sims/run2025/run.py`.
Labelling convention: we test BOTH `tick_frame_label` (places `1, 2, 3, 4, X`, Plain `5-2` with and without `run2022`'s `5x5 -> 3x3` `P`-seesaw) and `old_label` (Copy-4 `4x4 -> 3x3` seesaw, generations `1..4` and colours), and verify both `standard` and `bipartite` (`bip_g8_tits`) reflection orders.
Reference guides (used ONLY as a guide after exact computation, never fitted during projection construction): PDG 2026 (`sims/run1926/pdg/`, `notes/literature/pdg-ckm-2026.md`) and `MZ_MEM`.

## Predictions

1. **P1 (Principal angles & positive-definiteness of $\Pi_{38} \tilde{\Pi}_n$):**
   - For all five intermediate carrier-only pockets $E_{12}(\Phi_3)$, $E_{13}(\Phi_8)$, $E_{14}(\Phi_5)$, $E_{18}(\Phi_{12})$, and $E_{25}(\Phi_{18})$, $\Pi_{38}|_{V_n}$ is injective (rank $d_n = \dim V_n = 2, 4, 4, 4, 6$).
   - All principal squared cosines $\cos^2 \theta_i$ between $V_n$ and $V_{38}$ lie strictly in $(0, 1)$, and $V_{12}(\Phi_3), V_{14}(\Phi_5)$ (whose cyclotomic orders $3, 5$ divide $30$) have larger mean $\cos^2\theta$ with $V_{38}$ than $V_{13}(\Phi_8), V_{18}(\Phi_{12}), V_{25}(\Phi_{18})$.

2. **P2 (Blind roots on the 240 roots of $E_8$):**
   - Because $\Pi_{38}|_{V_n}$ is injective (P1), projecting $V_n \to V_{38}$ creates NO extra blind roots beyond those already in $\ker \tilde{\Pi}_n$ (e.g., 6 blind roots at $E_{13}$, and some blind roots at $E_{12}, E_{14}$).
   - The chained cascade $E_{13} \to E_{18} \to E_{25} \to E_{38}$ ($\Pi_{38}\tilde{\Pi}_{25}\tilde{\Pi}_{18}\tilde{\Pi}_{13}$) has rank $\le 4$ and at least the 6 blind roots of $E_{13}$.

3. **P3 (Induced shares $(\alpha_n, \omega_n)$ on $E_8$ roots):**
   - For every non-blind root $r$, $z_n(r) = \Pi_{38}\tilde{\Pi}_n(r, 0_{30}) \in V_{38}$ splits orthogonally into $E_8$ and $A_{29}$ pieces with $\alpha_n(r), \omega_n(r) \in (0, 1)$ and $\alpha_n(r) + \omega_n(r) = 1$.
   - Unlike `CRY-1771`'s $(\alpha_{38}, \omega_{38})$, which are constant on each of the 8 $c_8$-orbits, $\alpha_n(r)$ and $\omega_n(r)$ for $n < 38$ will **not** be constant on $c_8$-orbits (because $\tilde{\Pi}_n$ does not commute with $c_8$).

4. **P4 (Tits-lift invariance `std == bip_g8_tits`):**
   - Just as `Q13` and `Q18` were invariant in `run2022`, all five `std` vs `bip` intermediate projectors $P_n = (\tilde{\Pi}_n)_{:8,:8}$, composed operators $K_8^{-1} P_n K_8^{-1}$, Hermitian operators $h_{P_n}$, and cascades will satisfy `g8 * O_std * g8^-1 == O_bip` (and thus `std == bip_g8_tits` to $< 10^{-60}$ at 70-dps `mpmath` for mass spectra and $J_{\text{CKM}}$). *(Uncertainty: if any $n \in \{12, 14, 25\}$ has a `bip_ord(N)` conjugation whose $E_8$-restriction differs from $g_8$, this check will catch it immediately.)*

5. **P5 (`tick_frame_label` Plain `5-2` WITHOUT `P`-seesaw, zero free parameters & 1D scan):**
   - Adding `E38`-projected intermediate modem shares (`HL-35` $N, \psi^2, \operatorname{sech}^2$) and composed Hermitian operators ($K_8^{-1} P_n K_8^{-1}$, $h_{P_n}$, cascades) without `P`-seesaw will still be limited by the Plain `5-2` zero-diagonal up-type bottleneck (`ew > 4.0x` at unit weights), though complex $h_{P_n}$ will generate nonzero $J_{\text{CKM}}$ and CKM `max|dV|` near `~0.01–0.05`.

6. **P6 (`tick_frame_label` Plain `5-2` WITH `run2022`'s `5x5 -> 3x3` `P`-seesaw):**
   - With zero free parameters or only a 1D Higgs ratio/phase scan, `P`-seesaw + `E38`-projected intermediate operators will improve `t/c` relative to no-seesaw Plain `5-2`, but will **not** beat `run2022`'s 7-parameter `all13 = 2.04x` (predict best `all13 >= 3.0x`).

7. **P7 (`old_label` Copy-4 `4x4 -> 3x3` seesaw, zero-param & 1D scan):**
   - Without `run2024`'s multi-parameter $\lambda_{38}^k$ scalings, zero-param / 1D-scanned `E38`-projected intermediate operators + `HL-35` shares on Copy-4 seesaw will give rank 3 in all sectors and nonzero $J_{\text{CKM}}$, reaching better mass hierarchies than un-seesawed Plain `5-2` (predict `ew <= 10x` in 1D scan, `all13` in `3x..12x`).
