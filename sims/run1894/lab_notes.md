# Run 1894: S(M) of the nearly full shell, bottom-up; T = dM/dS

new: relative to CRY-739/791 (kappa only), CRY-858/870 (crowd temperature; S = A/4 an explicit hypothesis), CRY-1207 (Legendre pair), CRY-1183/1184 and VeryDarkBridge (radius of a place with k empty ticks): the places and counts of each shell rho_k..rho_(k+1), their scaling with M, and the constant c. Old map WAL-023/194/201/050/051 consulted top-down only (volume law of hidden fillings; two assumed weights): nothing carried across.
reproduced: rho_k = (M/2) B/(B-2k) (exact, sympy; alpha = k/B there); N at rho_1 = 1/(B-1); A_limit = 4 pi rho^2 psi^4 at M/2 = 16 pi M^2.

Searched first: registry find "area law" (only CRY-155/435/436 Wilson area law, CRY-479 top-down archive), seen.py "bits on the shell" (none), "dM = T dS" (old map WAL-032, WAL-114 only). Nothing on the shell's own count: this is new.

## Put in (guides, not results)
Links per BCC cube L = 8 (2 vertices x 4 undirected links; if 16 is meant, every c doubles). Links per volume L/a^3. Places per link psi^2 = (1+u)^2 (ruler) -> places per coordinate volume (L/a^3) psi^2 (p = 2). p = 4 or 6 (ruler dilating across as well) tried: c scales by 4, 16 (the choice matters). Place in shell k holds Q = B - k bits of B ticks. Link length ell = sqrt3 a/2; one-place-thick shell: 4 Delta rho/ell = 1.

## Predictions (written before the run; coordinator's P1-P3 plus mine)
P1 area law only if B ~ M/a, volume at fixed B. P2 T ~ 1/M iff S ~ M^2; a ~ order 1 l_P, not equal the bound. P3 Tolman crowd temperature disagrees at fixed B. Mine: P4 bits (B per place) stay M^3 even with B ~ M (places times B); only the PLACE count and per-place O(1) counts go as M^2.

## Results (out.txt, results.json)
Places in shell 0: P0 = 32 pi M^3 (3B^2-9B+7) / (3 a^3 (B-2)^3) -> 32 pi M^3/(a^3 B). At B = beta M/a: P0 = (2/beta) A/a^2 exactly in the limit (p=2). One-place-thick: beta = 8/sqrt3, c = sqrt3/4 = 0.433. Shell 1 places: same limit.
Exponents in M: fixed B (30, 120): every count (places, bits, empties, crowd), every shell, every region to u_cut: 3.000. B = beta M/a: places in one shell 2.0, bits in one shell 3.0, empties/crowd in shell k>=1 2.0 (crowd 2.1 from the ln B factor); a region to fixed u_cut: places 3, bits/empties/crowd 4.
Places across shell 0: fixed B grows as M (1.6, 16, 159 at B=30); B ~ M gives 1 (0.98 to 1.00).
T = dM/dS = a^2/(32 pi c M) when S = c A/a^2; = Hawking's 1/(8 pi M) iff c/a^2 = 1/4 l_P^-2. One-place B: a = 2 sqrt(c) = 1.316 l_P (cube side); T/T_H = 1/(4c) = 0.577 at a = l_P. CRY-582 bound is on the axis step (>= 1.1435 l_P); axis-step to cube-side conversion is a choice (CRY-582: not fixed); if a = 2 s the bound is a >= 2.287 l_P: then 1.316 fails, if a = s it passes. c/beta table: beta 2 -> a=2.0, beta 8 -> a=1.0.
Crowd: local |T| = 1/ln(B-1), Tolman far |T| = 1/((B-1) ln(B-1)) (negative sign: omega > alpha). Equal to 1/(8 pi M) needs (B-1)ln(B-1) = 8 pi M (eps = 1 energy per bit, a guide): B/M = 11.6, 6.2, 4.2, 3.1, 1.7 at M = 1, 10, 100, 1e3, 1e6: not constant. At B = beta M: T_far/T_H = 1.38, 0.88, 0.64, 0.35 for M = 10..1e6: falls as 1/ln M. At fixed B: ratio grows as M (T_far fixed, T_H falls). Self-consistent M* (fixed B, shell-1 crowd entropy, T = M/(3S) = T_far): 1.4, 6.6, 57 for B = 30, 120, 1000: one M per B.
Toy (bookkeeping, not the walk; 1D radial, places weighted rho^2 psi^2): (a) outside-in with room Q <= B(1+u)/2 fills the outermost shell first (all walkers land at the box edge): no bearing on the limit shell, a failure of the rule as a probe. (b) inside-out, walkers fall until blocked by a full place (Q = B): full ball radius grows with bits^(1/3), exponent 3.5 and 2.8 (bits ~ rho^3, volume) and u at its edge passes 1 (the ball lies inside its own M/2 once mu N > 2 rho_f), i.e. a ball of full places cannot be a self-consistent limit sphere; only a hollow shell can.

## Predictions scored
P1 held for places and for per-place counts; fails for bits (M^3 even then; my P4 held). P2 held as algebra; constant c = 2/beta is set by B's choice, so a is not fixed until B is. P3 held at fixed B; at B ~ M it differs by 1/ln M: no agreement for B ~ M exactly.
## Slips / limits
numpy trapz absent (replaced); first toy rule useless as a probe. Not Lean; no B derived; BCC link count and p are guides; the shell-k floor rule for the Q of a place is a reading; a hostile read not done. Mass bookkeeping not closed: bits times redshifted energy do not add to M for a family of M.
