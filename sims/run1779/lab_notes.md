# Run 1779: the Higgs-shaped pairs against the family triangle, and what stands still

Exact integers and fractions only (`run.py`, `.venv/bin/python`). Nothing outside this folder written.

## Searched first

`registry.py find` ("Higgs-shaped pair copies", "family triangle sides") and `seen.py` ("Higgs-shaped frames day",
"triangle mixing copies"), then read: ATLAS (the Higgs-shaped section, the turn of 24, the day, the twenty),
CRY-212, 221, 222, 231, 644, 664, 725, 824, 827, 832, 838, 246, 830, 831, 457; `TwoFives.higgs_rule`;
`OneWalkerPerChi`; run 1775 `probe.py` (Tvec, the 256 orders `bvec`, labels Fw/Rw), `frames_a_day_named.json`.

What is already known (not re-derived as new):
- CRY-221 / `higgs_rule`: 24 roots, colour 0, hypercharge +-1/2, outside the copies; shape A: forces' label = four slots
  other than one weak slot, room label a pair {j,k} of places 1..4; shape B (the negatives): one weak slot alone with
  the complement of the pair plus place 0. One Higgs-shaped pair of each hypercharge sign per pair of places, six pairs.
- CRY-664: M = H01 + H12 + H20, each H_ij a 2x2 involution s[[1, ubar],[u,-1]] on copies i,j (Lean, algebra only).
- CRY-838 (Lean): e1, e2 in M+ with e1+e2 a root: different copies, pairing -1, a (10,6) root; for e1 and each other
  copy exactly one partner e2 with e1+e2 neutral and colourless.
- CRY-827: the joining weight s(v)+s(massPair v) is 2 s_4: weak +1/2 for u and nu, -1/2 for d and e.
- ATLAS: the turn of 24, eight steps, carries {1,2}->{2,3}->{1,3}; the day moves a neutral weak-1/2 Higgs-shaped root by
  -3 plus rungs: -4 {1,2}, -3 {1,3}, -2 {1,4},{2,3}, -1 {2,4}, 0 {3,4} (computed by the atlas author, not a theorem).
- CRY-830: 28 roots at rest in the hub orientation ($A_1+A_2+A_4$, none a gauge root).

## Predicted (before computing)

P1. Each pair of places carries exactly 4 Higgs-shaped roots, 2 of them neutral (Q = 0): one of hypercharge +1/2
   (T3 = -1/2) and its opposite (Y = -1/2, T3 = +1/2). 12 neutral roots in all.
P2. For member types u, nu the joining root of CRY-838 is the neutral root with T3 = +1/2; for d, e the one with
   T3 = -1/2. For any pair of copies {a,b} the joining root of v in copy a to its partner in b is the SAME root as
   that of the corresponding member of b to its partner in a (symmetric), and depends only on {a,b} and the type.
   So the three sides {1,2},{2,3},{1,3} are the three pairs of copies, each with its own Higgs-shaped pair, and the same
   holds for {a,4}.
P3. P = s_7 s_8 acts on the room's places as a 3-cycle on places 1,2,3 (fixing 0 and 4) and so carries the Higgs-shaped
   roots {1,2}->{2,3}->{1,3} (or the reverse), keeping names; {a,4} -> {P(a),4}. (Possible slip: the cycle direction, or
   P may need the turn of 24 rather than P itself.)
P4. Hub orientation: f = 0 for the neutral pair on {3,4} (both signs), 2 more of the 24 at rest (charged, on {1,3}, the
   partners 3 frames away of the neutrals with f = -+3), 4 in all (the atlas' table has 4 of 24 at f = 0).
P5. Over the 256 orders, 'exactly one neutral pair at rest' is NOT true in every order (I expect orders with none and
   orders with several); the pair of places varies with the order. Weak guess.
P6. Frame gap between the two members of a weak pair is 3 in the hub orientation on all six pairs; in other orders it is
   |<alpha_weak, b>| = 3 for all (CRY-246: the weak pair always reads nought and three).

## Results


Scripts: `common.py` (E8 roots, labels, Tvec, the 256 orders `bvec` exactly as run 1775), `run.py` (parts A, B, C; output
`results.txt`, `orders256.json`), `run2.py` (named joining roots, P-equivariance, Gram, 256 orders of the twenty; output `results2.txt`).
Conventions: places = trip order of the copies: copy 1 = trip (1,0,0), copy 2 = (1,1,0), copy 3 = (1,1,1), fourth = (-3,-2,-1)
(this is also room wire 1, 2, 3, 4 of run 1775's `Rw`); $M^+$ = the four copies whose left doublets have $Y=+1/6$ (quarks), $-1/2$
(leptons). $r^{+}_{jk}$ = the neutral Higgs-shaped root on the pair {j,k} with $T_3=+\tfrac12,\ Y=-\tfrac12$; $r^{-}_{jk}=-r^{+}_{jk}$
($T_3=-\tfrac12,\ Y=+\tfrac12$). Charge $Q=T_3+Y$ from the `Q3, Y6, T2` of run 1775. All counts below are exact integer arithmetic (exact).

### A. The triangle

1. (exact) The 24 Higgs-shaped roots: 4 on each of the six pairs, 2 of them neutral: $r^{+}_{jk}$ and $r^{-}_{jk}=-r^{+}_{jk}$; the
   other two are the charged pair $(Q=-1,\,T_3=-\tfrac12,\,Y=-\tfrac12)$ and its opposite, $Q=+1$. P1 holds.
2. (exact) The 192 lines of CRY-838 sorted: for every $e_1\in M^+$ (64) and every other copy there is exactly one partner $e_2$ with
   $e_1+e_2$ neutral Higgs-shaped (192 lines). The partner is always the sixteen's own mass partner ($u\leftrightarrow u^c$,
   $d\leftrightarrow d^c$, $e\leftrightarrow e^c$, $\nu\leftrightarrow\nu^c$). The joining root does not depend on colour, is the same for
   $e_1$ in copy $a$ and for the same type in copy $b$ (root $a\to b$ = root $b\to a$), and is the same for $u,\nu,u^c,\nu^c$ and for
   $d,e,d^c,e^c$:
   $$u,\nu\ (T_3=+\tfrac12\text{ joining root}):\quad a\leftrightarrow b \;\mapsto\; r^{+}_{ab},\qquad
     d,e\ (T_3=-\tfrac12):\quad a\leftrightarrow b \;\mapsto\; r^{-}_{cd},\ \{c,d\}=\{1,2,3,4\}\setminus\{a,b\}.$$
   **So P2 failed in half:** up-type and neutrino joins sit on the pair $\{a,b\}$ itself; down-type and charged-lepton joins sit on the
   COMPLEMENTARY pair of places. Table (type: copies $a\leftrightarrow b$ : root):

   | copies | $u,\nu$ | $d,e$ |
   |---|---|---|
   | 1-2 | $r^+_{12}$ | $r^-_{34}$ |
   | 2-3 | $r^+_{23}$ | $r^-_{14}$ |
   | 1-3 | $r^+_{13}$ | $r^-_{24}$ |
   | 1-4 | $r^+_{14}$ | $r^-_{23}$ |
   | 2-4 | $r^+_{24}$ | $r^-_{13}$ |
   | 3-4 | $r^+_{34}$ | $r^-_{12}$ |

   Hence the electron's three triangle sides $\{1,2\},\{2,3\},\{1,3\}$ are carried by the three roots on the pairs
   $\{3,4\},\{1,4\},\{2,4\}$, the three "sides to the fourth copy"; the neutrino's and up-quark's by the roots on $\{1,2\},\{2,3\},\{1,3\}$.
   The sides to the fourth copy $\{1,4\},\{2,4\},\{3,4\}$ are carried for $e$ by the roots on $\{2,3\},\{1,3\},\{1,2\}$.
   Inside a partition $\{ab|cd\}$ of the four places the three roots are at right angles: $\langle r^+_{ab},r^-_{cd}\rangle=\langle r^+_{ab},r^+_{cd}\rangle=0$,
   and their sum and difference are not roots (exact). The pairings among all 12 neutral roots take the values $-2,-1,0,1$.
3. (exact) $P=s_7s_8$ ($s_8$ first; the other order is the inverse) permutes the copies $1\to2\to3\to1$, fixes the fourth, and carries
   $\{1,2\}\to\{2,3\}\to\{1,3\}\to\{1,2\}$ and $\{1,4\}\to\{2,4\}\to\{3,4\}\to\{1,4\}$ with every charge kept (Q, Y, T3 of each root).
   It is linear, so it carries each join root of $(a\to b)$ to the join root of $(Pa\to Pb)$, for every type (checked on all 192 lines).
   $P^3=1$ on the 240 (the eight steps of the turn of 24 are $P^8=P^{-1}$ on the places; the check here is with $P$ itself). P3 holds.
4. (exact) Gram matrices: the three up-type roots round the triangle $r^+_{12},r^+_{23},r^+_{13}$ have Gram $1+J$ (2 on the
   diagonal, 1 off it), and so do the three electron roots $r^-_{34},r^-_{14},r^-_{24}$ and the three $r^+_{14},r^+_{24},r^+_{34}$.
   $1+J$ is the Gram of the $P$-orbit of CRY-725 (eigenvalues 4, 1, 1 up to the factor); that the roots are the same ones as CRY-725's is NOT checked.
5. **What is the same and what is not.**
   - Same (exact): the family triangle's three sides are the three pairs of copies, each pair carrying one neutral Higgs-shaped pair
     $\pm r$ that joins left to right between those two copies; $P$ carries side to side and root to root; the copy graph of the
     crossing (CRY-644's $B=(J_4-1)\otimes K_{16}$) has exactly the six pairs of copies as edges, and the 192 lines are one root for each
     ordered (member, other copy). A hop along "the side's root" is therefore well defined for every member type.
   - Not the same: for $d$ and $e$ the root of the side $\{i,j\}$ lies on the complementary pair, not on $\{i,j\}$; so "each side carries
     its OWN Higgs-shaped pair" is true for $u,\nu$ and false for $e$, whose triangle uses the roots on the pairs through the fourth copy.
     The 2x2 mixing $s[[1,\bar u],[u,-1]]$ of CRY-664 acts on the copy label of ONE field; the root join takes a left member of copy $a$ to
     a right member of copy $b$ (e to $e^c$): a mass matrix $M_{ab}$ with one non-zero entry per ordered pair and no phase, no $1/\sqrt2$.
     The triangle's phase $u$, the factor $1/\sqrt2$ (the Hadamard) and the hop share $p=1/2$ of CRY-725 are not root data.
     Whether $H_{ij}$ IS the hop along the root, as an operator identity, is not shown (reading).

### B. What stands still

1. (exact) Hub orientation (`Tvec` = $(3,6,8,15,10,6,3,1)$): $f$ on the 24: $-4..4$ with counts $1,2,3,4,4,4,3,2,1$; exactly 4 at rest:
   - the NEUTRAL pair on $\{1,3\}$: $r^+_{13}$ and $r^-_{13}$, i.e. $(1,2,2,3,2,2,1,1)$ ($Q=0,Y=-\tfrac12,T_3=+\tfrac12$) and its opposite;
   - the CHARGED pair on $\{3,4\}$: $(-1,-2,-2,-3,-3,-2,-1,0)$ ($Q=-1$) and its opposite ($Q=+1$).
   **P4 failed**: I predicted the neutral pair on $\{3,4\}$ (from the atlas) and charged on $\{1,3\}$; it is the other way round.
   The atlas table "$-4,-3,-2,-2,-1,0$ on $\{1,2\},\{1,3\},\{1,4\},\{2,3\},\{2,4\},\{3,4\}$" is reproduced EXACTLY, but by the charged
   root $Q=+1,\,T_3=+\tfrac12,\,Y=+\tfrac12$ (the partner of $r^-$), not by a neutral one; the neutral roots' $f$ are
   $r^+$: $(1,0,-1,-1,-2,-3)$ and $r^-$: $(-1,0,1,1,2,3)$ on $\{12,13,23,14,24,34\}$. So the atlas's word "neutral" in that sentence is
   wrong for the hub orientation (or it uses another sign of hypercharge); this is a slip of the atlas, found here, not yet corrected there.
   In terms of rungs: $f(r^+_{jk})=-(\rho_j+\rho_k)$ with $\rho=(1,0,-1,-2)$ on places 1 to 4 (exact: neutral roots have $Q=0$, so $f$ is the room's rung only, CRY-246's $f=-3Q+\dots$).
2. The 28 at rest in the hub orientation: among the twenty (no colour, $Q=0$, weak $\pm\tfrac12$) the ones at rest are TWO pairs: the Higgs-shaped
   $r^\pm_{13}$ and a neutrino-type root of the fourth copy (room pair $\{0,4\}$, matter root with node-6 coefficient $-3$; whether it is $\nu_L$ or $\nu^c$ was not sorted) with its opposite. Run 1775's "colourless neutral
   pair with weak charge a half" is the first (its $T_3=\mp\tfrac12,Y=\pm\tfrac12$ matches); the second is a matter root, not Higgs-shaped. Neither is a gauge root.
   Hub join: $r^\pm_{13}$ joins $u,\nu$ of copies 1 and 3 (via $r^+_{13}$) and $d,e$ of copies 2 and 4 (via $r^-_{13}$ on the complement of $\{2,4\}$); both signs at rest, so
   up and down type both: the root and its opposite are the same $\chi$, it is not one sign.
3. 256 orders (exact; $e$ and $-e$ give the same rest set, so 128 distinct):
   - the 28 roots at rest: 28 in every order (all 256);
   - Higgs-shaped roots at rest: 2 in 128 orders, 4 in 128 orders;
   - neutral Higgs pair at rest: none in 64 orders, exactly one pair in 192; the pair: $\{1,2\}$ 16, $\{3,4\}$ 16, $\{1,3\}$ 40, $\{1,4\}$ 40, $\{2,3\}$ 40, $\{2,4\}$ 40.
   **P5 holds**: "exactly one neutral Higgs-shaped pair at rest" is false in 64 of the 256 orders (there is none), and the pair varies with the order.
   - counting the twenty (Higgs neutrals plus the neutrinos' $\{0,k\}$ pairs): at least one neutral pair at rest in every order (1 pair in 128, 2 in 128).
     The pair lists by order: see `results2.txt`.
   - the pattern $-4,-3,-2,-2,-1,0$ (atlas) as an $f$ of a neutral $r^\pm$: 8 of the 256 orders (e.g. $e=(1,1,1,-1,-1,-1,-1,1)$), none of which is the hub; irrelevant to the above but it is what the atlas author's day may be.
   - Reading, not result: a root with $f=0$ never leaves its frame, so it is in every frame alike; reading it as a constant background value
     (a vev-like thing) is a reading. Nothing shown here gives the pair a value, a scale or a role (CRY-222) would fit a root that does not move under the day, but that is a reading as well.
4. (exact) $|\langle b,\alpha_{\rm weak}\rangle|=3$ in all 256 orders: the two members of every weak pair (neutral and charged, on any pair of places) are 3 frames apart in every order. P6 holds.

### C. Table of the six pairs (hub orientation; $f=\langle\alpha,b\rangle$, frames a day; exact)

| pair | neutral $r^+$ ($T_3=+\tfrac12$): $f$ | its charged partner ($Q=-1$): $f$ | neutral $r^-$ ($T_3=-\tfrac12$): $f$ | its charged partner ($Q=+1$): $f$ | gap |
|---|---|---|---|---|---|
| {1,2} | $+1$ | $+4$ | $-1$ | $-4$ | 3 |
| {1,3} | $0$ | $+3$ | $0$ | $-3$ | 3 |
| {2,3} | $-1$ | $+2$ | $+1$ | $-2$ | 3 |
| {1,4} | $-1$ | $+2$ | $+1$ | $-2$ | 3 |
| {2,4} | $-2$ | $+1$ | $+2$ | $-1$ | 3 |
| {3,4} | $-3$ | $0$ | $+3$ | $0$ | 3 |

The gap between the two members of the weak pair is the same 3 as between $e$ and $\nu$ (CRY-246). The pairs {2,3} and {1,4} have the same $f$.
Rings under $P$: $\{1,2\}(1)\to\{2,3\}(-1)\to\{1,3\}(0)$ and $\{1,4\}(-1)\to\{2,4\}(-2)\to\{3,4\}(-3)$ for $r^+$. ($f$ is not $P$-invariant: P is not a symmetry of the day; not further tested.)

## Predictions scored

- P1 held. P2 failed in half (down-type joins are on the complement pair). P3 held (with P = s_7 s_8, s_8 first).
- P4 failed (neutral pair at rest is on {1,3}; the atlas' 0 on {3,4} is the charged member). P5 held (64 orders have none). P6 held.

## Slips and limits

- Slip: I expected the neutral pair at rest on {3,4} from the atlas; the atlas table is the charged member's. Atlas not edited (outside this folder).
- Slip in my first script: the colour-blind selector on strings returned 0; replaced by the Lean's own selector (pairing with nodes 1 and 3 equal to zero, hypercharge $\pm3/6$, node-6 coefficient even).
- The member names (u, d, nu, e and conjugates) are from charges $(Q,Y,T_3)$, the labels put in. "Left" = $T_3\neq0$.
- "Join" used as in CRY-838: $e_1+e_2$ a neutral colourless Higgs-shaped root with both in $M^+$ (the four sixteens); $M^-$ not scanned separately (it is the negatives).
- Not done: Lean statements of the tables (all would be `decide +kernel` finite checks); the equality of the Gram-$(1+J)$ roots with CRY-725's $\rho$'s; whether the mixing $H_{ij}$ equals the hop as an operator on the copy x member space; which $e$ is the atlas author's day.
- Everything marked exact is integer arithmetic on the 240 roots; the readings are marked reading.
