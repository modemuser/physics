# Run 1804: the dictionary between the two 3 + 1 (copies of a generation | null links of space-time)

Exploration; a lead, not a result. Exact arithmetic (fractions, sympy); not Lean.
Reused code: `sims/run1788/row.py` (E12 Cartan form, $\delta_j$, $n_j$, $\tau_j$, $u$, $w$, $s_j$, $E_a$, $w_0(A_6)$, $t_\beta$, $-1_{E_8}$, $g$; copied
into `run.py`, the 5040-element enumeration dropped), `sims/run1780/base.py` (E8 roots, labels, `RPLUS`), the day vector `Tvec`;
root test by Weyl reduction as in `sims/run1799/run.py` (re-written here for the Bourbaki numbering of run 1788). Records read: CRY-654, 851, 852, 853, 867, 868.

## Searched first
`registry.py find` and `seen.py` with "carriers copies steps of space", "tetrahedron copies links Weyl element", "family cycle rotation body
diagonal": 0 hits each. Known and read: CRY-852 (row of seven; $g(t_j)=s_{5-j}$; family cycle = conjugation by $\tau_4$), CRY-853, 867, 868
(Lean), CRY-654 (one A6 chain), CRY-851. Not in them: $g$ on the carriers, on the sums, on E8's roots, on matter; the conjugated family cycle;
the six reflections on matter roots with frames and on places; the one-sign statement.

## Predictions (written BEFORE computing; after a short hand derivation, said plainly)
Hand: $g$ linear and $g(u)=\tfrac12w+y$, $y=(3,4,6,9,8,6,4,2)$, $\langle y,\tau_j\rangle=(0,0,0,-2)$, $y^2=4$ (run 1788). Since $y\in E_8\otimes\mathbb Q$ with
projection $-2\tau_4$ on span$(\tau)$ of norm 4, $y=-2\tau_4$ exactly.
- P1 (0.99) $g(\tau_j-\tau_k)=n_{5-j}-n_{5-k}$, all 12; the carriers go onto the steps (the 12 differences, all real roots).
- P2 (0.9) $g(\tau_j)=n_{5-j}-\tau_4$ (norm 1, not a root, not null); $g(u)=\tfrac12w-2\tau_4$; $g(\tau_j+\tau_k)=n_a+n_b-2\tau_4$: a real root of E12, pairing $-6$
  with $w$, NOT $n_a+n_b$ (norm $-2$): they differ by $-2\tau_4$ of norm 4 and the norms add as $-2+4$.
- P3 (0.6) $g^{-1}(n_j)$ and $g^{-1}(w)$ are not purely in span$(\tau)$; no clean "time = $i\times u$" under $g$. ($g^{-1}$ of the time direction has components in E8 outside the copies' span.)
- P4 (0.9) $gFg^{-1}$ with $F=s_7s_8$ is a product of two of the reflections of nodes 11, 12 (a 3-cycle of $n_2,n_3,n_4$, fixing $n_1$ and all of E8 pointwise):
  the turn by a third about $s_1$; it preserves the lattice spanned by the $n_j$. The other three diagonals: $F_m$ = product of two carrier reflections (moves copy 4);
  $gF_mg^{-1}$ = the third-turn about $s_{5-m}$.
- P5 (0.8) $g(\alpha)=-w_0(\alpha)-\langle\alpha,\beta\rangle(w+P)$ for $\alpha\in E_8$; $g$ does NOT permute the 240 roots (few of them stay in E8); most go to roots with a time part.
- P6 (0.8) Nodes 7, 8 swap copies at fixed frame and fix every link; node 9 swaps $E_3\leftrightarrow E_4$ (copy 3 with copy 4 one frame on), moves out of span$(n)$; nodes 10-12 leave E8 part
  fixed and permute the links' frame index ($\alpha+n\delta_1\mapsto\alpha+n\delta_2$) and the places of the link lattice by transposing coordinates.
- P7 (0.8) One change does it: $n_j=\tau_j|_{u\mapsto w/2}$, i.e. replacing the unit $u$ by $w/2$ with $\langle w/2,w/2\rangle=-3=-3\langle u,u\rangle$ (the part $\tfrac12u$ of norm $+\tfrac14$ becomes
  $\tfrac14w$ of norm $-\tfrac34$); the tetrahedron parts are identical. Not a sign of the whole form.

## Results (files: `run.py` -> `output.txt`, `results.json`; `run2.py` -> `output2.txt`; all exact; the same `g` as CRY-868, $\beta=-\nu^c_4$, the first copy-4 member)
Convention: $E_{12}\otimes\mathbb Q=E_8\oplus\mathrm{span}(n_j)$-decomposition `dec()`; links $c_j$ mean $x=(E_8\text{ part})+\sum c_jn_j$. $P=\tau_1+\tau_2+\tau_3-3\tau_4$.

1. **Pairs (exact).** $g(\tau_j-\tau_k)=n_{5-j}-n_{5-k}$, all 12; the 12 steps are real roots of E12 (Weyl reduction). $g(u)=\tfrac12w-2\tau_4$ ($y=-2\tau_4$ exactly: $y$ lies in span$(\tau)$),
   $g(\tau_j)=n_{5-j}-\tau_4=-E_{8-j}$ (norm 1, $\langle\cdot,w\rangle=-3$), $g(\tau_j+\tau_k)=n_a+n_b-2\tau_4$ ($\{a,b\}=\{5-j,5-k\}$): real roots, $\langle\cdot,w\rangle=-6$, links pairing $\{-1,-2\}$;
   $n_a+n_b$ itself has norm $-2$, is an imaginary root; the difference $-2\tau_4$ has norm 4. $g^{-1}(s_j)=t_{5-j}$, $g^{-1}(n_a-n_b)=\tau_{5-a}-\tau_{5-b}$.
   $g^{-1}(n_j)=w+h_j$, $h_j\in E_8$ of norm 12 (pairing $-1$ with three of the $\tau$, $0$ with one); $g^{-1}(w)=4w+h$, $h\in E_8$, $|h|^2=180$, $\langle g^{-1}w,u\rangle=-6$. So the time direction has no preimage in span$(\tau)$.
2. **Fourth copy / first link (exact).** $E_4=\tau_4-n_1=\tau_4+\delta_1$ and $E_{3+j}=\tau_4-n_j$: "one frame on" is the case $j=1$ of "displaced by link $j$"; $n_1=-\delta_1$ (the stack's own null direction, CRY-552). $g(\tau_4)=-E_4$, $g(t_4)=s_1$.
   $gFg^{-1}=s_{12}s_{11}$ for $F=s_7s_8$ (order 3; fixes $n_1$ and E8 pointwise; $n_2\to n_4\to n_3\to n_2$ in the code's convention): the third of a turn about $s_1$. Each of the four rotations $F_m$ (product of two carrier reflections, moving the other three copies; fixes all $n_j$) goes to the product of the two matching step reflections: the third of a turn about $s_{5-m}$. $g$ is an integral isometry (checked). The rotation permutes generators $n_j$ so the lattice they span is preserved (exact); that it is a symmetry of the walk's rule is by hand (the scattering coin is symmetric in the four links; the combined step's rotations were not tested here).
3. **Matter (exact).** $g(\alpha)=-w_0(\alpha)-\langle\alpha,\beta\rangle(w+P)$ for every root of E8 (asserted for all 240); images all norm 2. Only 20 of 240 stay in E8 (as E8 roots): they have $\langle\alpha,\beta\rangle=0$, $w_0\alpha=\alpha$, $g\alpha=-\alpha$ (12 orthogonal to span$(\tau)$ and $\beta$, 8 with pairing $\pm\tfrac12$ to all $\tau_j$). So $g$ is not a permutation of the 240.
   One copy of the 16 (copy $c$) goes to three classes of link part: 10 roots to (E8 root) $+n_{5-c}$ = stack roots at frame $-1$ along link $5-c$ (names $u,d,u^c,e^c$: the 10 of SU(5)), 5 to E8 part of norm 8 with links $-(1,1,1,0)$-type ($d^c,e,\nu$: the $\bar5$), 1 to E8 part norm 20, links $(1,1,1,2)$-type ($\nu^c$). Electron family: $g(e^c_c)=n_{5-c}-e^c_4$, $g(-e^c_c)=e^c_4-n_{5-c}$; $g(\pm e_L)=\pm(\text{E8 part of norm 8, projection }\tfrac52\tau_4-\tfrac12\sum_{j<4}\tau_j)\mp(1,1,1,0)\text{-type links}$; $\langle g(e_L),w\rangle=9$, $g(e^c)$: $-3$. All real roots of E12. The 10+5+1 split is the same for all 16 choices of $\beta$ (run2), so it is not an artefact of $\beta=\nu^c_4$; the labels of which class goes where I have not tracked across $\beta$.
   **Choice of $\beta$ (not in CRY-868's statement).** All 16 members of copy 4 give $g(t_j)=s_{5-j}$. $g(u)=-u-\langle u,\beta\rangle(w+P)$ with $\langle u,\beta\rangle=\mp\tfrac12$: the 8 members $u,\nu$ (and conjugate $u^c,\nu^c$) give $g(u)=+\tfrac12w-2\tau_4$ (as above), the other 8 ($d,e,d^c,e^c$) give $g(u)=-\tfrac12w+\dots$ (the time part reversed). The sign of time is the choice of an up-type or down-type member of copy 4; $g(\tau_j)=n_{5-j}-\tau_4$ is for the first kind.
4. **Table.** See report. Day: $\langle b,\tau_j\rangle=(1,0,-1,-2)$, $\langle b,n_j\rangle=0$, $\langle b,u\rangle=-1$, $\langle b,w\rangle=0$; carriers $\tau_j-\tau_k$ have day $\langle b,\tau_j\rangle-\langle b,\tau_k\rangle$, steps $0$; Higgs-shaped $\tau_j+\tau_k$: $1,0,-1,-2$ sums $\in\{1,0,-1,-2,-3\}$, $n_j+n_k$: 0.
   The 21 roots $E_a-E_b$ of the row: 3 carriers at frame 0 ($a,b\le3$), 6 steps, and **12 mixed**, $E_a-E_{3+j}=(\tau_a-\tau_4)+n_j$ ($a\le3$): a change of copy together with a hop along link $j$; for $j=1$ ($=E_a-E_4$) this is "carrier plus one frame" (CRY-254's node-9 move). Reflections (table of run 1804): $s_7,s_8$ swap copies 1-2, 2-3 at fixed frame, fix every $n_j$ and every place; $s_9$ swaps copy 3 at frame 0 with copy 4 at frame 1 (E8 part changes; $s_9(n_j)=n_j-\alpha_9$ for $j\ge2$: it does not preserve span$(n)$, the joint); $s_{10},s_{11},s_{12}$ fix the E8 part and swap links (1,2), (2,3), (3,4): a stack root $\alpha+n\delta_1\mapsto\alpha+n\delta_2$ ("frame $n$ along link 1" to "along link 2"), a place $\sum a_jn_j$ to the place with $a_k,a_{k+1}$ swapped. Adjacent reflections do not commute ($s_9s_{10}\ne s_{10}s_9$), non-adjacent do.
5. **Differences (exact).** Gram on span$(\tau)$ = identity (rank 4); on span$(n)$ = $-(J-1)$, eigenvalues $(1,1,1,-3)$. $\langle u,u\rangle=1$, $\langle w/2,w/2\rangle=-3$; $n_j=\tau_j|_{u\mapsto w/2}$ (the same $t_j=s_j$ parts): $\langle n_i,n_j\rangle=\langle\tau_i,\tau_j\rangle-1$ for all $i,j$ (check true). A sum of a pair: $u+(t_j+t_k)$ vs $w/2+(s_j+s_k)$, $|t_j+t_k|^2=|s_j+s_k|^2=1$ and $t_j+t_k=-(t_l+t_m)$ on both sides (the three axes), norms $+2$ vs $-2$ solely from $u$ vs $w/2$.

## Predictions scored
P1 held. P2 held for $\beta=\nu^c_4$ (the one fixed in CRY-868) but NOT for all 8 down-type choices: there the time part flips sign (not foreseen; the choice of $\beta$ was not recorded as a choice). P3 held ($g^{-1}w=4w+h$, not in span$(\tau)$; also not foreseen: $g^{-1}n_j=w+h_j$, every link goes to the full time vector plus an E8 vector). P4 held ($gFg^{-1}=s_{12}s_{11}$, all four rotations). P5 held (20 of 240 stay; not foreseen: the sixteen splits 10+5+1). P6 held, plus the 12 mixed roots (not foreseen). P7 held (exactly: $\langle n_i,n_j\rangle=\langle\tau_i,\tau_j\rangle-1$).
## Slips
- `run.py` prints a placeholder line "F_4 ... equals s7 s8 or s8 s7: None [True]" (no test behind it); the actual check is the line before it: $gF_4g^{-1}$ = product of step reflections, and $gFg^{-1}=s_{12}s_{11}$ for $F=s_7s_8$. A label in a matter row "= +matter-" is `kind()`'s name for the E8 root $-e^c_4$ (the label routine only names copy members of positive sign).
- The "octahedron" lines of section 4 check Gram equality of $t_j-t_k$ and $s_j-s_k$ and $t_j+t_k=-(t_l+t_m)$, not an octahedron as a figure (by hand: the six $\pm$ axes).
## Limits
- $g$ is one of several (16 choices of $\beta$; also any element of the tetrahedron's symmetry); statements about $g$ on non-tetrahedral vectors ($u$, $w$, matter) depend on the choice (item 3). "A symmetry of the walk" for the third-turn rotation is by hand. Nothing in Lean. The 10+5+1 reading is a reading.
