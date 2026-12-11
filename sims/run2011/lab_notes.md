# Run 2011: 30-Mode DFT Galois Decomposition and Projection of `E38`'s Pocket Wave onto `E12`'s Null Links

**Question.** (1) Decompose all 30 DFT modes ($k = 0 \dots 29$) on the 30-tick cycle of $E_8 / c_8$ into $(\mathbb{Z}/30\mathbb{Z})^\times$ Galois orbits (the 8 $E_9$ modes, 8 primitive $E_{38}$ modes, and 14 mixed-period modes $\Phi_6, \Phi_{10}, \Phi_{15}$) and map every cyclotomic factor of `CRY-1769`'s repeated returns (`E9, E13, E14, E15, E18, E21, E25, E30, E38, E39`) and all $E_N$ ($N \ge 1$) to the 30th roots of unity. (2) Project `E38`'s 30-step pocket wave $v_t = c_{38}^t \Pi_P r = (u(t), 0, w(t))$ (and compare with unprojected $c_{38}^t r$ and `physics.frame.frame(u(t))`) onto `E12`'s four null links $n_1 \dots n_4$, computing exact $f_{38}(t)$, own time $T(t)$, squared rest length $m^2(t)$, time-averages, RMS norms $\sum_t f_{38,i}(t)^2$, and 30-mode DFT power across all 8 $c_8$-orbits of matter roots in both `old_label` and `tick_frame_label`, and in `standard`, `bipartite`, `c_rev_chain` (`c'`), and `literal` (`lit`) reflection orders.

---

## Searched first
- `.venv/bin/python scripts/registry.py find E38 cyclotomic DFT` and `.venv/bin/python scripts/seen.py E38 cyclotomic DFT`.
- `.venv/bin/python scripts/registry.py find Coxeter mirror pocket` and `.venv/bin/python scripts/seen.py Coxeter mirror pocket`.
- Inspected `SPINE-INDEX.md` (`HL-32`, `HL-47`, `HL-55`, `HL-88`), `registry/headlines.json`, `CRY-1760`, `CRY-1761`, `CRY-1769`, `CRY-1771`, `CRY-1772`, `sims/run2007/run.py` & `lab_notes.md`, `sims/run2006/run.py` & `lab_notes.md`, `sims/run1996/run.py`, `sims/run1972/run.py`, `src/python/physics/frame.py`, `src/python/physics/spacetime.py`, `src/python/physics/labels.py`, `src/python/physics/tick.py`, `src/python/physics/e8.py`.
- **On file:** `CRY-1769` (run 2006: Coxeter polynomials $E_1 \dots E_{39}$, repeated-return $\kappa_m(j)$), `CRY-1771` (run 2007: 8 $c_8$-orbits $O_0 \dots O_7$, `w_{10}(t)` and `g_t(r)` complementary $8+8$ DFT modes), `CRY-1611` (`physics.frame.frame`, $T = \sum f_i$, $m^2 = T^2 - \sum f_i^2$).
- **Not on file:** exact algebraic proof over all $N \ge 1$ of which 30th roots of unity vanish on $P_N(x)$ (especially why $\Phi_6, \Phi_{10}, \Phi_{15}$ never appear), and the exact projection $\Pi_{L_4}(v_t)$ of `E38`'s pocket wave onto `E12`'s four null links $n_1 \dots n_4$ ($f_{38}(t), T(t), m^2(t)$, DFT power, and order-invariance).

---

## Tested (`sims/run2011/run.py`)
- Exact arithmetic throughout: `sympy` Rationals, integer matrices, $\mathbb{Q}[z]/\langle \Phi_{30}(z)\rangle$ for the exact 30-point DFT, $\mathbb{Q}[t]/\langle t^4 + t^3 - 4t^2 - 4t + 1\rangle$, and $\mathbb{Q}(\varphi)$ ($\varphi^2 = \varphi + 1$, $\sqrt{5} = 2\varphi - 1$). `mpmath` (70 dps) not used in any core algebraic result. `src/python/physics/` strictly read-only. Ran in `33.28s` (`out.txt` 527 lines, `results.json`).
- **Orders:** `standard` (`(4,2,3,5,1,6,7,8,9..38)`), `bipartite` (`bip_order_N(38)`), `c_rev_chain` (`(4,2,3,5,1,6,7,8,9,38..10)`), `literal` (`(38..1)`).
- **Labels:** Both `physics.labels.old_label` (Copies `1..4`, 16 states) and `physics.labels.tick_frame_label` (kinds `Q, u^c, d^c, L, e^c`, bars, `nu^c/singlet`, and five places `1,2,3,4,X`).

---

## Failed predictions first (`sims/run2011/predictions.md`, written before `run.py`)
1. **FAILED — Order dependence of $\Pi_{L_4}(v_t)$ (P2.3):** I predicted that reversing the chain `c_rev_chain` (`c'`) relative to `standard` (`c`) would alter the relative phases of $w_{10..13}(t)$ and change $\langle T^2 \rangle$ and $\langle m^2 \rangle$. **This failed:** across ALL FOUR reflection orders (`standard`, `bipartite`, `c_rev_chain`, `literal`), the orbit-by-orbit values of $\langle m^2 \rangle$, $\sum_t T(t)^2$, $\sum_t \|f_{38}(t)\|^2$, sign counts of $T(t)$ and $m^2(t)$, and all exact DFT orbit-sums are **identical**! Moreover, $\sum_t f_{38, i}(t)^2$ takes the symmetric pattern `[a, b, b, a]` in `standard`, `c_rev_chain`, and `literal`, and `[b, b, a, a]` in `bipartite`.
2. **Partially failed — Unprojected `d=3` support (P2.3):** I predicted unprojected $\Pi_{L_4}(c_{38}^t r)$ spreads across all 30 modes (all 8 divisor classes). While true on 31 of 32 `(order, orbit)` runs, in `literal` order on $O_1$ the $d=3$ ($\Phi_3$) DFT power vanishes (`nonzero_d = [1, 2, 5, 6, 10, 15, 30]`).
3. **Resolved "Do not know" items (P2.3):**
   - $\Pi_{L_4}(v_t)$ has **strictly negative** $\langle m^2 \rangle < 0$ (**space-like on average**) on all 8 orbits (`O1, O3, O5, O6, O7` are space-like at all 30 ticks; `O0, O2, O4` reach $m^2(t) > 0$ at `4, 10, 2` ticks respectively), whereas `physics.frame.frame(u(t))` has **strictly positive** $\langle m^2_u \rangle > 0$ (**time-like on average**) on all 8 orbits.
   - For `physics.frame.frame(u(t))` (holding `C_4 = s_0 s_8 s_7` fixed), `sum_t T_u(t)^2` is identical across all 4 orders, whereas `avg(m^2_u)` and `sum_t fu_i^2` agree between `standard` and `c_rev_chain` (same `c_8`) and differ in `bipartite` and `literal`.

All predictions in **Part 1** (P1.1, P1.2, P1.3: exact 8 Galois orbits of $k=0..29$, `CRY-1769` mapping, and algebraic proof that $\Phi_6, \Phi_{10}, \Phi_{15}$ NEVER divide $P_N(x)$ for ANY $N \ge 1$) and **Part 2** (P2.1, P2.2: orbit invariance, $T(t) = -w_{13}(t)/3$, $t+15$ antisymmetry, $\Phi_{30}$-only support of $f_{38}, T$, and even-mode $d \in \{1, 3, 5, 15\}$ support of $m^2(t)$ including $\Phi_{15}$) **held**.

---

## Results (STRUCTURE first, READING after)

### 1. STRUCTURE: All 30 DFT modes ($k = 0 \dots 29$) and Coxeter polynomials $P_N(x)$
Under $(\mathbb{Z}/30\mathbb{Z})^\times = \{1, 7, 11, 13, 17, 19, 23, 29\} \cong \mathbb{Z}_2 \times \mathbb{Z}_4$, the 30 modes partition into 8 Galois orbits indexed by period $d = 30/\gcd(k, 30)$, and $(x - 1)P_N(x) = x^{N-2}(x^3 - x - 1) + (x^3 + x^2 - 1)$ ($N \ge 3$, identical in all 4 orders) determines exact vanishing for **all $N \ge 1$** via $N \bmod d$:

| Period $d$ | $\phi(d)$ | Modes $k \pmod{30}$ | Role | Exact vanishing in $P_N(x)$ for ALL $N \ge 1$ |
|---:|---:|---|---|---|
| $1$ ($\Phi_1$) | $1$ | $\{0\}$ | $E_9$ (steady) | $N = 9$ only ($\Phi_1^2$; $P_N(1) = 9 - N$ for $N \ge 3$) |
| $2$ ($\Phi_2$) | $1$ | $\{15\}$ | $E_9$ (flip) | $N = 2$ ($\Phi_2^2$) and all odd $N \ge 1$ |
| $3$ ($\Phi_3$) | $2$ | $\{10, 20\}$ | $E_9$ (colour) | All $N \equiv 0 \pmod 3$ ($N \ge 3$) |
| $5$ ($\Phi_5$) | $4$ | $\{6, 12, 18, 24\}$ | $E_9$ (five) | All $N \equiv 4 \pmod 5$ ($N \ge 4$) |
| $6$ ($\Phi_6$) | $2$ | $\{5, 25\}$ | mixed-period | **NEVER** ($|A|^2 = |B|^2 = 7$, non-unit ratio) |
| $10$ ($\Phi_{10}$) | $4$ | $\{3, 9, 21, 27\}$ | mixed-period | **NEVER** ($|A|^2 = |B|^2 = t^3 - 3t + 3$, non-unit ratio) |
| $15$ ($\Phi_{15}$) | $8$ | $\{2, 4, 8, 14, 16, 22, 26, 28\}$ | mixed-period | **NEVER** ($|A|^2 = |B|^2 = t^2 - t + 1$, non-unit ratio) |
| $30$ ($\Phi_{30}$) | $8$ | $\{1, 7, 11, 13, 17, 19, 23, 29\}$ | $E_{38}$ (pocket) | All $N \equiv 8 \pmod{30}$ ($N = 8, 38, \dots$) |

*(Here $t = 2\cos(2\pi/30) = \zeta_{30} + \zeta_{30}^{-1}$ in $\mathbb{Q}[t]/\langle t^4 + t^3 - 4t^2 - 4t + 1\rangle$, where $t_6 = \varphi - 1, t_{12} = -\varphi$.)*

**Mapping to `CRY-1769` repeated returns ($E_9 \dots E_{39}$):**
- $E_9$: $\Phi_1^2 \Phi_2 \Phi_3 \Phi_5$ $\to$ all 8 $E_9$ modes $\{0, 6, 10, 12, 15, 18, 20, 24\}$.
- $E_{13}$: $\Phi_2 \Phi_8 \cdot \text{deg }8$ $\to$ $k=\{15\}$ (+ off-cycle $\Phi_8$).
- $E_{14}$: $\Phi_5 \cdot \text{deg }10$ $\to$ $k=\{6, 12, 18, 24\}$.
- $E_{15}$: $\Phi_2 \Phi_3 \cdot \text{deg }12$ $\to$ $k=\{10, 15, 20\}$ (NOT $\Phi_6$).
- $E_{18}$: $\Phi_3 \Phi_{12} \cdot \text{deg }12$ $\to$ $k=\{10, 20\}$ (+ off-cycle $\Phi_{12}$).
- $E_{21}$: $\Phi_2 \Phi_3 \Phi_8 \cdot \text{deg }14$ $\to$ $k=\{10, 15, 20\}$ (+ off-cycle $\Phi_8$).
- $E_{25}$: $\Phi_2 \Phi_{18} \cdot \text{deg }18$ $\to$ $k=\{15\}$ (+ off-cycle $\Phi_{18}$).
- $E_{30}$: $\Phi_3 \Phi_{12} \cdot \text{deg }24$ $\to$ $k=\{10, 20\}$ (+ off-cycle $\Phi_{12}$).
- $E_{38}$: $\Phi_{30} \cdot \text{deg }30$ $\to$ all 8 primitive modes $\{1, 7, 11, 13, 17, 19, 23, 29\}$.
- $E_{39}$: $\Phi_2 \Phi_3 \Phi_5 \cdot \text{deg }32$ $\to$ 7 $E_9$ modes $\{6, 10, 12, 15, 18, 20, 24\}$.
*(Off-cycle cyclotomics in $E_1 \dots E_{39}$ are solely $\Phi_8$ at $N=5,13,21,29,37$, $\Phi_{12}$ at $N=6,18,30$, and $\Phi_{18}$ at $N=7,25$.)*

### 2. STRUCTURE: Projecting $v_t = c_{38}^t \Pi_P r$ onto `E12`'s four null links $n_1 \dots n_4$
Since $E_{12} = E_8 \oplus_\perp L_4$ ($L_4 = \operatorname{span}(n_1 \dots n_4)$) with $G_{L_4} = I_4 - J_4$, $G_{L_4}^{-1} = I_4 - \frac{1}{3} J_4$, and $v_t = (u(t), 0, w(t))$ has $u(t) \perp L_4$ and $v_t[8] = 0$, the exact projection $\Pi_{L_4}(v_t) = \sum_{i=1}^4 f_{38, i}(t) n_i$ depends solely on the four doorway nodes $(w_{10}, w_{11}, w_{12}, w_{13})$:
$$f_{38}(t) = \left(w_{10} - \tfrac{1}{3}w_{13},\; w_{11} - w_{10} - \tfrac{1}{3}w_{13},\; w_{12} - w_{11} - \tfrac{1}{3}w_{13},\; \tfrac{2}{3}w_{13} - w_{12}\right), \quad T(t) = -\tfrac{1}{3} w_{13}(t),$$
with $m^2(t) = T(t)^2 - \sum_{i=1}^4 f_{38,i}(t)^2$. Because $v_t(c_8^s r) = v_{t+s}(r)$ and $v_{t+15} = -v_t$:
- Time-averages $\langle f_{38,i} \rangle = 0$, $\langle T \rangle = 0$ identically; $m^2(t+15) = m^2(t)$.
- Across all 4 tested orders (`standard`, `bipartite`, `c_rev_chain`, `literal`), all orbit invariants below are **identical** (`D = 1711^2 = 2927521`, `3D = 8782563`, `9D = 26347689`, `45D = 131738445`):

| Orb | $n(r)$ | $\langle m^2 \rangle$ ($\Pi_{L_4}$) | signs $m^2$ `(-,0,+)` | $\sum_t T^2$ ($\Pi_{L_4}$) | $\sum_t \|f_{38}\|^2$ | $\sum_t f_{38,i}^2$ pattern (`std`: `[a,b,b,a]`, `bip`: `[b,b,a,a]`) | $\langle m^2_u \rangle$ (`frame(u(t))` `std`) |
|---:|---:|---:|---|---:|---:|---|---:|
| `O0` | `370/1711` | `-112720 / 8782563` (`-0.012835`) | `(26, 0, 4)` | `318192 / D` | `1445392 / D` | `a = 962056/3D, b = 1206032/3D` | `25320 / 49619` (`+0.5103`) |
| `O1` | `550/1711` | `-3922198 / 131738445` (`-0.029773`) | `(30, 0, 0)` | `1272724 / 9D` | `24805912 / 9D` | `a = 5965180/9D, b = 6437776/9D` | `54832 / 148857` (`+0.3684`) |
| `O2` | `594/1711` | `-3408808 / 131738445` (`-0.025876`) | `(20, 0, 10)` | `2355424 / 9D` | `22808272 / 9D` | `a = 3693844/9D, b = 7710292/9D` | `301568 / 744285` (`+0.4052`) |
| `O3` | `626/1711` | `-4676438 / 131738445` (`-0.035498`) | `(30, 0, 0)` | `801572 / 9D` | `28860200 / 9D` | `a = 6842096/9D, b = 7588004/9D` | `331456 / 744285` (`+0.4453`) |
| `O4` | `670/1711` | `-4163048 / 131738445` (`-0.031601`) | `(28, 0, 2)` | `1884272 / 9D` | `26862560 / 9D` | `a = 4570760/9D, b = 8860520/9D` | `358864 / 744285` (`+0.4822`) |
| `O5` | `698/1711` | `-4885966 / 131738445` (`-0.037088`) | `(30, 0, 0)` | `1235572 / 9D` | `30551368 / 9D` | `a = 5895940/9D, b = 9379744/9D` | `138632 / 744285` (`+0.1863`) |
| `O6` | `774/1711` | `-5640206 / 131738445` (`-0.042814`) | `(30, 0, 0)` | `764420 / 9D` | `34605656 / 9D` | `a = 6772856/9D, b = 10529972/9D` | `195928 / 744285` (`+0.2632`) |
| `O7` | `894/1711` | `-1960352 / 43912815` (`-0.044642`) | `(30, 0, 0)` | `458656 / 3D` | `12220768 / 3D` | `a = 597604/D, b = 4317572/3D` | `93544 / 248095` (`+0.3770`) |

- **Exact 30-mode DFT power:**
  - $f_{38, i}(t)$ and $T(t)$ live **100% on $\Phi_{30}$** ($d=30$, $k \in \{1,7,11,13,17,19,23,29\}$; all other 22 modes are 0), with $\sum_{k \in \Phi_{30}} P_T(k) = \frac{1}{30}\sum_t T(t)^2$.
  - $m^2(t)$ vanishes identically on all 15 odd modes ($d \in \{2, 6, 10, 30\}$) and is **strictly nonzero** on all 4 even Galois classes ($d \in \{1, 3, 5, 15\}$), transferring quadratic energy into the $\Phi_{15}$ mixed-period modes (alongside $\Phi_1, \Phi_3, \Phi_5$). Notably, $\sum_{k \in \{10, 20\}} P_{m^2}(k)$ pairs the Galois $\sigma^2$-partners identically: `(O0, O7) = 128/73188025`, `(O1, O6) = 170528/5928230025`, `(O2, O4) = 43808/5928230025`, `(O3, O5) = 3872/237129201`.
- **Unprojected $c_{38}^t r \to \Pi_{L_4}$:** Not periodic, grows exponentially via the Salem root $\lambda_{38}$, varies root-by-root within $O_0$ (6 distinct $\sum_t T^2$ across first 6 roots), and spreads DFT power across all 8 classes $d \mid 30$ (except $O_1$ in `literal` where $d=3$ cancels).
- **Labellings (`old_label` and `tick_frame_label`):** Every orbit $O_0 \dots O_7$ holds matter roots in both labellings (explicit species/copy and kind/place tables in `out.txt` lines 87–172, 192–277, 402–487); `standard` and `c_rev_chain` share identical orbit memberships (`c_8` unchanged), while `bipartite` and `literal` permute fixed-label root memberships (preserving the sorted 8-orbit spectrum).

**READING.** The 30-tick mode hierarchy splits cleanly: $E_9$ holds the 8 period-`1,2,3,5` carriers and $E_{38}$ holds the 8 primitive $\Phi_{30}$ modes, while the 14 mixed-period modes ($\Phi_6, \Phi_{10}, \Phi_{15}$) never appear in any $E_N$ Coxeter eigenspace ($N \ge 1$) — yet $\Phi_{15}$ emerges dynamically in the quadratic invariant $m^2(t)$ when `E38`'s $\Phi_{30}$ pocket wave projects onto `E12`'s null links $n_1 \dots n_4$. Under $\Pi_{L_4}$, the projected chain wave is space-like on average ($\langle m^2 \rangle < 0$) across all 8 orbits (with only `O0, O2, O4` briefly visiting $m^2(t) > 0$), contrasting with the time-like average of `physics.frame.frame(u(t))` on the $E_8$ side.

---

## Slips and Limits
- **Slips:** None in `sims/run2011/run.py`; all internal algebraic assertions (Parseval checks, $T = -w_{13}/3$, $t+15$ antisymmetry, $P_N$ recurrence) passed on the first run (`33.28s`).
- **Limits:** Tested 4 reflection orders (`standard`, `bipartite`, `c_rev_chain`, `literal`), not all $2^{37}$ orientations of $E_{38}$; `tick_frame_label` evaluated in the fixed `CS5`/`CSB5` frame (`physics.labels`). Not proven in Lean. No comparison with measured masses.

## New relative to which record
- Relative to `CRY-1769` (run 2006) and `CRY-1771` (run 2007): completes the 30-mode Galois decomposition, proves algebraically for all $N \ge 1$ why $\Phi_6, \Phi_{10}, \Phi_{15}$ never divide $P_N(x)$ while mapping `CRY-1769`'s returns to the 30 modes, computes the exact projection $\Pi_{L_4}(v_t)$ onto `E12`'s four null links $n_1 \dots n_4$ (finding $\langle m^2 \rangle < 0$, $\Phi_{15}$ emergence in $m^2(t)$, $\Phi_3$ $\sigma^2$-pairing, and order-invariance across `standard`, `bipartite`, `c_rev_chain`, `literal`), and contrasts with `physics.frame.frame(u(t))` and unprojected $c_{38}^t r$.

## Next computation
Project the full `E12` vector $\Pi_{E_{12}}(v_t) = u(t) + \Pi_{L_4}(v_t)$ or test how the 4-link projection $f_{38}(t)$ pairs with `E12`'s static matter frames `frame(r)` (`CRY-1611`) and `E12`'s link-turn operator $s_{10} s_{11} s_{12}$ (`CRY-1512`), or prove the order-invariance of $\Pi_{L_4}(v_t)$'s invariants across all $E_{38}$ orientations.
