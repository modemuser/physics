# Run 2013 Predictions (closed before running `sims/run2013/run.py`)

**Task:** Verify the exact 360-storey mirror overlap atlas and tower ceilings across all $E_N$ ($N \ge 3$), checking every cyclotomic divisor $d \le 240$ and exact polynomial factorization $P_N(x)$ at all key overlap storeys.

**Searched first:**
- `.venv/bin/python scripts/registry.py find "E39" "E38" "cyclotomic"` and `"360" "overlap" "E69"` (`CRY-1000`, `CRY-1753`, `CRY-1769`, `CRY-1773`).
- `.venv/bin/python scripts/seen.py "above E38" "E68" "E69"` and `"coxeter-above-e8" "E349"` (no record yet covers the complete 360-storey overlap atlas).

**Closed predictions:**
1. **Period of the mirror atlas (P1):** The seven finite clocks below the modem have periods $(2, 3, 5, 8, 12, 18, 30)$, whose exact least common multiple is $\operatorname{lcm}(2, 3, 5, 8, 12, 18, 30) = 360$, so every clock congruence and multi-clock overlap above $E_9$ repeats strictly modulo `360` (starting from the first super-cycle $N = 9 \dots 368$).
2. **Ceiling on finite cyclotomics up to $d = 240$ (P2):** For every $N \ge 3$, using $(x - 1) P_N(x) = x^{N-2}(x^3 - x - 1) + (x^3 + x^2 - 1)$, ONLY the eight cyclotomic polynomials $\Phi_1, \Phi_2, \Phi_3, \Phi_5, \Phi_8, \Phi_{12}, \Phi_{18}, \Phi_{30}$ ever divide $P_N(x)$ for any $d \le 240$ (with exact congruences $N \equiv k \pmod h$ for $(h,k) = (1,0), (2,1), (3,0), (5,4), (8,5), (12,6), (18,7), (30,8)$). No clock of order $> 30$ (or intermediate $d \notin \{1,2,3,5,8,12,18,30\}$) appears anywhere up to $d = 240$.
3. **Maximal overlaps & last new patch (P3):** At most 4 clocks meet at any storey $N \ge 9$: the two maximal 4-clock patches are $\{E_1(2), E_3(3), E_4(5), E_5(8)\}$ first at $E_{69}$ (`3` times per `360`, at `69, 189, 309`) and $\{E_1(2), E_4(5), E_5(8), E_7(18)\}$ first at $E_{349}$ (`1` time per `360`), making $E_{349}$ the final brand-new maximal overlap patch of the tower before the super-cycle closes at $E_{368}$.
4. **Three hard separation walls & universal five-clock bridge (P4):** Among the $\binom{7}{2} = 21$ pairs of finite clocks: $E_8(30)$ is incompatible with all six other clocks (always standing alone at $N \equiv 8 \pmod{30}$), $E_6(12)$ never meets $E_1(2), E_5(8), E_7(18), E_8(30)$, and $E_7(18)$ never meets $E_3(3), E_6(12), E_8(30)$. The five-clock $E_4(5)$ is the sole clock pairwise compatible with all other clocks except $E_8(30)$ (`E9/E39`, `E29`, `E54`, `E79`).
5. **Exact factorization at key overlap storeys (P5):** Direct exact polynomial division of $P_N(x)$ at $N \in \{9, 13, 18, 21, 25, 29, 38, 39, 54, 61, 68, 69, 79, 189, 309, 349, 368, 369\}$ reproduces the exact CRT-predicted $\Phi_h$ product for each storey, with $P_N(1) = 9 - N$ identically (`0` at $N=9$, $-360$ at $N=369$).
