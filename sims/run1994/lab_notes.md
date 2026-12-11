# Run 1994: a modem at every return? E13's carrier of period 8, and E14 through E13 (7 Dec 2026)

Exact (integers, sympy rationals; `src/python/physics/` read-only). `predictions.md` (closed before computing), `run.py`, `out.txt`, `draft_record.json`.
Element: $c_n$ = the tick in the standard order (4,2,3,5,1,6,7,8,0) then $s_{10},\dots,s_n$, a Coxeter element of $E_n$ = E8 + links
(run 1989's split basis, Gram diag(E8; 0 on, -1 off the diagonal)). n = 13, 14; controls 12, 15.
Side: iterating a Coxeter element above the stack is a probe (no ticks above the modem in the project's split), as in runs 1989 and 1991.
Labels: older labels (`old_label`) and the tick's own (`tick_frame_label`); each statement says which. No measured value was used.

## Searched first
`registry.py find` and `seen.py`: 'modem E13', 'Coxeter cyclotomic carrier', 'second modem', 'ring of eight', 'Phi_8 pocket generations',
'period 8 E13'. Nothing on a modem above E9, nothing on what E13's part of period 8 reads of an E8 root. On file and built on:
CRY-534 (E13's $\Phi_8$ pocket: positive 4-space, det 196, rank one over $\mathbb Z[\zeta_8]$, meets E8 in 0), CRY-328 (ladder 9, 13, 18, 25, 38),
CRY-1649, CRY-1652 (thirty bits = steady part + carriers 2, 3, 5; mean square $v^2 + r$), CRY-1745, CRY-1747 (ring of five on the places),
CRY-1752 (a ring is kept iff its period divides n - 9), CRY-1753 (returns), CRY-1754 (frames above twelve).

## Tested
1. For each cyclotomic factor $\Phi_m$ of $c_n$: the projector $P_m$ (a polynomial in $c_n$), the lattice $V_m = E_n \cap \ker\Phi_m(c_n)$, and the
   periodic part $\langle c^t P a, x\rangle$ of $g_t = \langle c^t a, x\rangle$ for all 240 roots a and the readers x = θ, node 9, each added node, each link,
   and a generator $x_0$ of $V_m$.
2. E13's four independent bits of period 8 as forms on E8, written in the older labels and tabulated in both labellings.
3. $V_5(E_{14})$ against $V_8(E_{13})$, $V_2(E_{13})$ under $E_{13}\subset E_{14}$: Gram numbers, principal angles, and the composed reading $P_5\Pi_8 a$.

## Results (STRUCTURE unless marked READING)

### 1. What an instance at $E_n$ is
- **No steady part above E9.** $\chi_{E_n}(1) = 9 - n$ (by hand from the formula of run 1991; computed -3, -4, -5, -6 at n = 12..15). Only E9 has the
  factor $(x-1)^2$: the fixed line and the shear, i.e. the day sum $f$ and the stack. At every $n \ge 10$ the sum of the periodic part over its period is 0
  for every root and every reader; the vector that would be b is $\sum_t c^{-t}x_0 = 0$, norm 0. No count is carried.
- **The whole sequence is not periodic.** $\langle c^t a, x\rangle$ is whole numbers but grows (the other factor has one real root above 1, exact by Sturm;
  E13: $\langle c^t\theta,\theta\rangle$ = 2, -1, -2, -3, -4, -5, -3, -3, -4, -6, -8, -14, -17, ...).
- **For lattice readers the periodic part is not whole.** θ, node 9..n, the links: common denominators E12: 4; E13: 3 (period 2), 7 (period 8);
  E14: 11; E15: 7 (period 2), 5 (period 3). At E13 every such reader sees the period-8 part; links 1, 3, 5 are blind to the period-2 part.
- **For readers in the pocket lattice the bits are whole and exactly periodic, with no projection needed**: $g_t(a) = \langle c^t a, x_0\rangle = \langle a, c^{-t}x_0\rangle$.
  The lattices (all positive definite, each meets E8 in 0 and the links' space in 0):

  | storey | period | Gram | det | shortest | number (one orbit of $\pm c$) |
  |---|---|---|---|---|---|
  | E12 | 3 | [[8,4],[4,8]] | 48 | 8 | 6 |
  | E13 | 2 | [[12]] | 12 | 12 | 2 |
  | E13 | 8 | [[4,-1,0,1],[-1,4,-1,0],[0,-1,4,-1],[1,0,-1,4]] | 196 | 4 | 8 |
  | E14 | 5 | [[8,3,4,5],[3,6,2,4],[4,2,6,3],[5,4,3,8]] | 605 | 6 | 10 |
  | E15 | 2 | [[14]] | 14 | 14 | 2 |
  | E15 | 3 | [[10,5],[5,10]] | 75 | 10 | 6 |

  In each the shortest vectors are one orbit of the turn (with signs), so the reader is fixed by the lattice up to its own turn: nothing is chosen.
- **E13, period 8** ($x_0$ = (-2,-3,-5,-6,-5,-4,-2,-1; 0,-1,0,0,0), $|x_0|^2 = 4$, $\langle x_0, c x_0\rangle = -1$): for all 240 roots
  $g_{t+8} = g_t$, $g_{t+4} = -g_t$, so four independent whole numbers a root; values in {0, ±1, ±2}.
  Energy rule (Parseval over the two planes, written without √2; holds on all 240 and for every reader):
  $$\frac18\sum_{t<8} g_t^2 = \tfrac14\,|P_8a|^2\,|P_8x|^2 + \tfrac12\,\langle P_8a, c\,P_8a\rangle\,\langle P_8x, c\,P_8x\rangle ,$$
  for $x_0$: $|P_8a|^2 - \tfrac12\langle P_8a, cP_8a\rangle$. The second term is there because no reader has equal parts in the two planes
  (at E9 θ has equal parts in the ring of five's two planes, which is why CRY-1652 has one term a ring).
  Classes by (empty ticks E, ticks with a bit Q; mean square): (0, 8; 1): 32; (2, 6; 3/2): 66; (4, 4; 1/2): 118; (4, 4; 2): 2; (6, 2; 1): 16; (8, 0; 0): 6.
  Always as many + as - bits. $|P_8 a|^2 \in \{0, 3/7, 4/7, \dots, 16/7\}$.
  Six roots have no part of period 8 (three orthogonal pairs): older labels e (gen 3), u^c (gen 2, one colour), d (gen 1, one colour) and opposites;
  tick's labels u^c at places 1, 2, X and opposites.
  The added nodes read by $x_0$: node 9 gives (0,0,1,-1,0,0,-1,1) and node 9+j the same word j ticks later (j = 0..4); the links give (1,1,1,1,-1,-1,-1,-1),
  (0,1,1,0,0,-1,-1,0), (1,0,1,0,-1,0,-1,0), (1,1,0,0,-1,-1,0,0), (1,1,1,-1,-1,-1,-1,1).
- **E13, period 2**: $u$ = (-2,-4,-4,-6,-4,-4,-2,-2; -1,1,-1,1,-1), $|u|^2 = 12$; E8 part purely in the tick's ring of two; bit $\pm\langle a, u\rangle \in \{0, \pm2, \pm4\}$ (126, 112, 2 roots).
- E8 parts by the tick's rings: period 2 purely ring two, period 3 purely ring three, period 5 purely ring five (CRY-1752 reproduced);
  the period-8 space's E8 part has rank 4 and is a mixture of all four rings (squared parts of $e_0$: 1/30, 1/2, 2/3, 14/5).

**Is 'a modem at E13' a fact in this sense?** Half. Fact: whole bits of period 8 (and 2) with a decomposition into two planes and an energy rule,
read by a reader the lattice fixes. Not there: a steady part, a day sum, counts with a sign, the shear that hands a count to a link (the stack).
E9's modulation is 'whole bits = steady part + carriers'; E13 has carriers only.

### 2. What E13's carrier of period 8 sees (the four forms $g_t(a) = \langle a, e_t\rangle$, $e_t$ the E8 part of $c^{-t}x_0$)
Older labels (every form on E8 is a combination of Y, T3, $p_1$, $p_3$, B-L, $c_6$, $c_7$, $c_8$; generation is $(c_6, c_7, c_8)$):
$$g_0 = -p_3 - c_6 + c_7,\qquad g_1 = -p_1 - c_7 + c_8,$$
$$g_2 = -Y - T_3 + \tfrac23 p_1 + \tfrac13 p_3 - c_8,\qquad g_3 = Y + T_3 - \tfrac13 p_1 - \tfrac23 p_3 - (B-L).$$
- $e_0, e_1, e_2$ lie half in the generation chain (α7, α8, θ) and half in its D5 (squared lengths 2 + 2); $e_3$ lies wholly in D5 (blind to generation).
- So it **does tell the older generations apart**, additively: gen 2 - gen 1 = (1,-1,0,0) (the bits of α7), gen 3 - gen 2 = (0,1,-1,0) (α8),
  gen 4 - gen 3 = (1,1,2,0). In $g_0, g_1$ the generation enters in the same shape as colour: $(p_3, p_1)$ beside $(c_6 - c_7, c_7 - c_8)$ = (1,0), (0,1), (0,0), (-1,-1) for gen 1..4.
- **Lepton against down**: told apart, by the same shift in every generation (e - d = (-1,0,1,0), (0,1,0,1) or (1,-1,1,1) by colour, identical in all four
  generations): it is a function of charge and colour, linear. No generation-dependent difference between lepton and down in the bits.
- Energies $\sum_{t<4} g_t^2$: e: 2, 2, 0, 6 (gen 1..4); ν: 2, 2, 2, 4; e^c: 2, 2, 4, 2; ν^c: 2, 2, 2, 4; quarks 0 to 8 depending on colour. Order one; zeros are the six blind roots.
- The bits are a function of (kind, colour, T3, generation) and of nothing less.
Tick's own labels: the bits depend on the place (e^c at places 1, 2, 3, 4, X: (1,0,-1,0), (0,-1,0,-1), (-1,0,-1,0), (1,0,1,0), (0,1,0,-1), energy 2 at all five) and on
everything else; not a function of the label's classes. The period-2 bit is a function of the tick's (kind, colour, T3) and blind to the place (it is the ring of two);
in the older labels it is $2Y - 2T_3 - (B-L) - c_6 + 2c_7 - 2c_8$.

### 3. E14 through E13
- Reproduced: E14's period-5 space has E8 part purely in the tick's ring of five. Its direct bits $h_t(a) = \langle c_{14}^t a, y_0\rangle$ are whole, period 5,
  and obey $h_t(Wa) = h_{t+1}(a)$ (the clock on the places); $|P_5a|^2 \in \{0, 6/11, 8/11, 10/11, 14/11, 16/11\}$.
- Inclusion: (e, c_1..c_5) -> (e, c_1..c_5, 0). $V_5(E_{14})$ is not inside E13 (sixth-link coordinate 1 on one basis vector); $V_8(E_{13})$ is not kept by $c_{14}$;
  the two 4-spaces meet in 0 (sum of dimension 8). Cross Gram $\langle K5_i, K8_j\rangle$ = [[-1,-1,2,-2],[1,-2,1,0],[-1,0,0,-1],[1,-2,2,-2]], rank 4.
  Squared cosines of the four principal angles: the roots of $(154x^2 - 73x + 5)(154x^2 - 41x + 1)$: $(73 \pm \sqrt{2249})/308$, $(41 \pm \sqrt{1065})/308$
  (about 0.39, 0.083, 0.24, 0.027). Period-2 line of E13 against $V_5(E_{14})$: squared cosine 5/66. So: at an angle, neither nested nor orthogonal; mostly orthogonal.
- Composition $a \mapsto P_5\Pi_8a$ ($\Pi_8$ the orthogonal projector on $V_8(E_{13})$): 32 nonzero values of $|P_5\Pi_8a|^2$ from 37/1078 to 421/1078 (ratio 11.4) and 0 on the six blind roots.
  The bits through E13 are not whole (denominator 14) and do not obey the clock $h_t(Wa) = h_{t+1}(a)$.
  Tick's labels, e^c (one root a place): direct $|P_5a|^2$ = 6/11 at every place; through E13: 38/539, 50/539, 50/539, 50/539, 38/539 at places 1, 2, 3, 4, X:
  two values, ratio 25/19, so it does not tell three places apart (places 2, 3, 4 are equal). u^c: 0 and 30/539 to 170/539 (ratio 17/3).
  Older labels: e by generation 38/539, 107/1078, 0, 145/1078 (direct: 6/11, 0, 6/11, 8/11). Order one, no hierarchy; the zeros are exact.
- **Answer to the question**: E14's ring of five reads an E8 root directly, whole and with its clock; it does not need E13's part. Read through E13 first, the
  ring of five loses whole bits and its clock and separates less (two values on the five places for e^c).

## Predictions
- Held: P1.1 (periodic part of lattice readers not whole; denominators 7, the projector's 14), P1.2 (pocket readers whole, $g_{t+4} = -g_t$), P1.3 (no steady part),
  P1.4 (Parseval with two terms; no reader has equal parts), P1.6, P2.1, P2.2, P2.3, P3.1, P3.2.
- **Failed**: P1.5: I expected every E8 root to have a part of period 8; six have none.
- Partly: P3.3: values through E13 differ from E14's alone and are of order one (held), but I did not expect that they separate less than E14 alone
  (two values on five places for e^c), nor the loss of the clock and of whole bits.
- Not predicted: generation entering $g_0, g_1$ in the same shape as colour; node 9+j carrying node 9's word j ticks later.

## Slips
- First pass had the energy rule's second coefficient as 1 instead of 1/2 (my algebra); the check failed, was corrected by hand derivation, and the run redone.
- The block on the six blind roots was added after the first pass (identification only, no new question).

## Limits
- One Coxeter order (tick standard, then added nodes ascending). Other orders conjugate the pockets by elements that do not keep E8, so the forms $e_t$ and the
  label statements of step 2 may change; not computed. CRY-534's pocket (another order) is isometric (det 196) but not the same sublattice.
- E18, E25, E38 not computed here; that they have no steady part follows from $\chi(1) = 9 - n$; their carriers' readings of E8 are not enumerated.
- The tick's labels do not name single colours, so 'function of the label' is tested only up to that.
- 'Through E13' was taken as orthogonal projection on $V_8$ then $P_5$; reading by E13's period-2 line then the ring of five was given only as a cosine (5/66).
- Not in Lean. No measured values used.

## New relative to
- CRY-534 (the $\Phi_8$ pocket as a lattice): here what it reads of each E8 root, as whole bits with an energy rule, its four forms in the older labels, the six blind roots.
- CRY-1752, CRY-1753 (which factors occur where): here that no return has a steady part ($\chi(1) = 9 - n$), the pocket lattices at E12 to E15 with a reader fixed up to the turn, and the Gram numbers between E14's ring of five and E13's parts.
- CRY-1649, CRY-1652 (E9's modulation and energy rule): here the analogue above E9 and where it differs (no steady part; two-term rule).
- CRY-1745, CRY-1754 (generations at E12, above twelve): here E13's carrier tells older generations apart linearly, and E14's ring of five through E13 separates less than alone.

## Opinion (mine)
'A modem at every return' is one device only in its carrier half. Each return has a carrier of its own period, read as whole bits by a reader the lattice itself fixes:
that is real and the same construction each time. But the modem at E9 is three things at once: a count (the steady part, with the shear that hands it to a link), the carriers,
and the projection. The count exists only where $x - 1$ divides the polynomial, which is E9 alone. So above E9 I would say 'a carrier at every return', not 'a modem'.
For generations: nothing at E14 has to pass through E13. The interesting thing at E13 is separate: its carrier reads generation beside colour in one form ($g_0, g_1$).

## Next (one computation)
The same four forms for the other Coxeter orders of E13 that keep the tick as the E8 block (added nodes descending, added nodes first): are $g_0, g_1$ still 'colour plus generation', i.e. is that the structure's or the order's?
