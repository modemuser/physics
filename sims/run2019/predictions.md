# Predictions for Run 2019 (before writing or running `run.py`)

**Task:** Honor the Higgs = neutrino same-slot constraint (`CRY-1627`, `CRY-1694`) inside the $\tilde{g}_8$-invariant 4-part Hermitian identity ($h_O(a, b) = \langle a, O b \rangle + i \langle a, O J b \rangle$ for $O \in \{I, K_8^{-1}, Q_{13}, Q_{18}, Q_{25}\}$ + $J_{13}$ and multi-storey weights, `standard` vs `bipartite` under $\tilde{g}_8$).

## Predictions (closed before any computation)

1. **Neutral `40x40` rank, nullspace lifting, and $\tilde{g}_8$-invariance:**
   - *Baseline:* Bare real `40x40` (`h_O = 1`) has rank 24 for one pair (`{4, X}`) and rank 36 for 10 distinct prime weights (`M5`), leaving 2 massless states in `L^0 \oplus Lbar^0`. With uniform weight `1` on all 10 pairs and `h_O = 1`, we expect rank $\le 36$ (possibly lower due to symmetric cancellation).
   - *Lifting by $h_O$ and multi-storey weights:* We predict that turning on the complex Hermitian pairing $h_O$ (for $O \in \{I, K_8^{-1}, Q_{13}, Q_{18}, Q_{25}\}$ and $J_{13}$) lifts the `40x40` nullspace to **full rank 40** (`20x20` block $B$ rank 20) on generic multi-storey and uniform weights. *Uncertainty:* We do not know whether any Lie-algebraic identity on `40x40` survives $h_O$ to leave rank 36 or 38; we will test both `M_{SS} = 0` (pure `L^0/Lbar^0` VEVs as in `M5`) and `M_{SS} \neq 0` (`S_20` Majorana brackets $a + b + s = 0$ and/or storey metric).
   - *$\tilde{g}_8$-invariance:* Full Tits-lifted `bip_g8_tits` will match `standard` identically (0 discrepancy at 70 dps) on all spectra, PMNS, $v(h)$, CKM, and $J_{\text{CKM}}$, whereas `bip_fixed` and `bip_g8_nococy` will differ.

2. **(a) Natural joining-root weights $v(h)$ on the 10 `L^0` slots:**
   - The lightest eigenstate(s) / Schur complement of the neutral `40x40` block will select a non-uniform, hierarchical weight vector $v(h)$ across the 10 `L^0` slots when multi-storey weights are present, rather than picking a single isolated pair like `{4, X}` alone. *Uncertainty:* We do not know in advance whether the lightest state of $G_{20} = B B^\dagger$ projects predominantly onto `L^0` vs `Lbar^0` or onto a specific `Pc_pairs` triple, nor whether `M_{SS}` from `S_20` brackets is invertible.

3. **(b) Neutrino mass-squared ratio $\Delta m_{21}^2 / \Delta m_{31}^2$ and PMNS:**
   - Because $U_e$ (from `e^c x L^-`) and $U_\nu$ (from the `3x3` Schur complement or lightest-3 projection onto `L^0(Pc_pairs)`) probe distinct root sub-blocks, we predict **large $O(1)$ mixing in $\theta_{12}$ and $\theta_{23}$** and **nonzero $J_{\text{PMNS}}$** for complex $h_O$.
   - However, with zero free parameters we predict that $\theta_{13}$ will likely be larger than the PDG value ($\sin^2\theta_{13} \approx 0.0217$) or that $\Delta m_{21}^2 / \Delta m_{31}^2$ will miss the PDG ratio ($\approx 0.0301$) by more than a factor of 2 unless multi-storey scales naturally hit the $\sim 1:5$ mass splitting.

4. **(c) Neutral-selected $v(h)$ plugged into charged-fermion plain `5 - 2` Part 4 (no fitting):**
   - Plugging neutral-selected $v(h)$ into `up`, `dn_wide`, `lep_wide` will preserve up rank 3, `lep != down`, and $J_{\text{CKM}} \neq 0$, and multi-storey-induced hierarchy in $v(h)$ can produce hierarchical CKM ($|V_{ub}| < |V_{cb}| < |V_{us}|$).
   - We predict it will **not** simultaneously satisfy all 9 charged-fermion mass ratios (`u,c,t, d,s,b, e,mu,tau`) within $1.3\times$ of PDG / $M_Z$ without additional generation-scale physics (consistent with `run2015`'s 0 simultaneous 9-fermion passes).

## Labellings & Reflection Orders
- Will carry both **tick's five places** (`1, 2, 3, 4, X`, `physics.labels.tick_frame_label`) and **older labels** (`physics.labels.old_label` cross-check where relevant, though the 10 `L^0` slots belong to the tick's five places).
- Will test both **standard** and **bipartite** reflection orders (both fixed labels and full $\tilde{g}_8$-conjugated Tits-lifted labels).
- Will write `phi` for $\sqrt{5}$ (golden ratio $\varphi = (1+\sqrt{5})/2$ in `Q(phi)` where needed).
