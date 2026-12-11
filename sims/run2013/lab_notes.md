# Run 2013 — The 360-Storey Overlap Atlas and Tower Ceilings

**Question.** Map the complete system of multi-clock mirror overlaps and tower ceilings across the infinite exceptional series $E_N$ ($N \ge 3$), verifying which finite cyclotomic clocks ever appear in $P_N(x)$ up to $d = 240$, which pairs and subsets of the seven clocks $(2, 3, 5, 8, 12, 18, 30)$ can ever meet, and where the tower closes.

## Searched first
- `.venv/bin/python scripts/registry.py find "E39" "E38" "cyclotomic"` and `"360" "overlap" "E69"`: found `CRY-1000`, `CRY-1753`, `CRY-1769`, `CRY-1773`.
- `.venv/bin/python scripts/seen.py "above E38" "E68" "E69"` and `"coxeter-above-e8" "E349"`: no prior record maps the full 360-storey overlap atlas (`lcm = 360`).
- Read `spine/coxeter-above-e8.md` and `registry/headlines.json` (`HL-34`: `"Coxeter element above E8"`).

## Tested (`sims/run2013/run.py`)
- Exact arithmetic throughout (`sympy` integers and rational polynomials in $\mathbb{Q}[x]/\langle\Phi_d(x)\rangle$); `sys.dont_write_bytecode = True`.
- Checked all cyclotomic divisors $\Phi_d \mid P_N(x)$ for $1 \le d \le 240$ and all $N \ge 3$ using $(x-1)P_N(x) = x^{N-2}(x^3 - x - 1) + (x^3 + x^2 - 1)$ (Coxeter-order invariant since all orders on a tree conjugate).
- Computed pairwise CRT compatibility across all $21$ pairs of the seven finite clocks, all $14$ multi-clock overlap combinations over one complete $360$-storey super-cycle $N = 9 \dots 368$, and exact polynomial factorizations of $P_N(x)$ at $18$ key ceiling/overlap storeys $N \in \{9, 13, 18, 21, 25, 29, 38, 39, 54, 61, 68, 69, 79, 189, 309, 349, 368, 369\}$.

## Predictions vs Results
- All 5 pre-registered predictions (**P1–P5**) in `sims/run2013/predictions.md` held identically (`0` failed predictions; an internal Python count assertion on exact vs superset occurrences in `run.py` was corrected before the passing final run).

## Results (`STRUCTURE` vs `READING`)

- **STRUCTURE — No finite clocks above 30 ($d \le 240$):** Across $1 \le d \le 240$, ONLY $\Phi_1$ ($N=9$ double root; $P_N(1) = 9-N$), $\Phi_2$ ($N \equiv 1 \pmod 2$), $\Phi_3$ ($N \equiv 0 \pmod 3$), $\Phi_5$ ($N \equiv 4 \pmod 5$), $\Phi_8$ ($N \equiv 5 \pmod 8$), $\Phi_{12}$ ($N \equiv 6 \pmod{12}$), $\Phi_{18}$ ($N \equiv 7 \pmod{18}$), and $\Phi_{30}$ ($N \equiv 8 \pmod{30}$) ever divide $P_N(x)$ for any $N \ge 3$.
- **STRUCTURE — Period 360 and 3 hard separation walls:** Since $\operatorname{lcm}(2,3,5,8,12,18,30) = 360$, every mirror combination repeats modulo `360` ($N = 9 \dots 368$ is the complete first super-cycle, with $E_{368}$ closing $E_{38}$'s class and $E_{369}$ repeating $E_{39}$). Across the $21$ pairs, `11` meet and `10` NEVER meet:
  - $E_8(30)$ is isolated from all six other clocks (always $8 \pmod{30}$; in particular $E_9$ and $E_{38}$ never share a storey, and are neighbours $(E_8, E_9), (E_{38}, E_{39}), (E_{68}, E_{69}), \dots$).
  - $E_6(12)$ sits at $0 \pmod 6$, so it never meets `2, 8, 18, 30`.
  - $E_7(18)$ sits at $1 \pmod 3$, so it never meets `3, 12, 30`.
  - $E_4(5)$ is the sole clock compatible with every other clock except $E_8(30)$.
- **STRUCTURE — The 8 maximal 3- and 4-clock overlap patches:** At most 4 clocks meet at once, across `14` distinct overlap subsets in `[9..368]`, headed by `8` maximal ($\ge 3$-clock) patches:
  - `E_9` (period `30`, exact `9` times/360): `E1(2), E3(3), E4(5)` (also `E_39` after `E_9` loses $\Phi_1^2$).
  - `E_21` (period `24`, exact `12`/360): `E1(2), E3(3), E5(8)`.
  - `E_29` (period `40`, exact `5`/360): `E1(2), E4(5), E5(8)`.
  - `E_54` (period `60`, exact `6`/360): `E3(3), E4(5), E6(12)` (maximal $E_6$ patch).
  - `E_61` (period `72`, exact `4`/360): `E1(2), E5(8), E7(18)`.
  - `E_69` (period `120`, exact `3`/360 at `69, 189, 309`): `E1(2), E3(3), E4(5), E5(8)` (maximal colour patch).
  - `E_79` (period `90`, exact `3`/360): `E1(2), E4(5), E7(18)`.
  - `E_349` (period `360`, exact `1`/360): `E1(2), E4(5), E5(8), E7(18)` (the grand odd-storey patch; final brand-new patch before `E_368`).
- **READING (the ladder of ceilings):** $E_8$ (finite ceiling), $E_9$ (unique modem with a count), $E_{12}$ (space-time), $E_{38}$ (first complete 30-step octave where all 7 finite clocks have appeared and $\lambda_{38} = 1.324689$ is within `0.000029` of the plastic limit), and $E_{368}$ with its final new overlap at $E_{349}$ (the absolute mirror-combination ceiling, after which everything repeats every `360` storeys with linear mirror factors $\kappa_m(j) = 1 + j(\kappa_m(1) - 1)$).

## Slips & Limits
- Exact cyclotomic scan covers $d \le 240$ (beyond $d = 240$, Gross–Hironaka–McMullen literature theorem is standard, not proved here).
- This run maps congruence and factorization; what the coexisting pockets at $E_{21}, E_{29}, E_{54}, E_{61}, E_{69}, E_{79}, E_{349}$ couple to inside $E_N$ is left for future probes if needed.

## New relative to existing records
- Extends `CRY-1000`, `CRY-1753`, `CRY-1769`, and `CRY-1773` with the complete pairwise compatibility matrix (`11` meeting, `10` disjoint), the `360`-storey super-cycle enumeration (`14` multi-clock combinations, `8` maximal 3/4-clock patches closing at $E_{349}$), direct exact verification of $P_N(x)$ up to $N = 369$, and the separation theorem showing $E_9$ and $E_{38}$ never merge anywhere in the tower.
