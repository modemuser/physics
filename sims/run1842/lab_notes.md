# Run 1842: what is the tick in E12 (four per-link ticks, Eichler days, democratic tick)

Searched first: registry find / seen for Eichler, translation, stack, affine, tilt, shear (CRY-552 already has the E9/E12 day as Eichler(-n_1, b); CRY-1010 the tick at E12 fixing n_1).

## Expectations (before computing)
- T_j = nine reflections of affine diagram j (e9 replaced by beta_j = -n_j - theta), gain along n_j only.
- T_j^30 = Eichler(-n_j, b); T_i T_j^-1 a pure shift along n_j - n_i (coordinator's guess); no finite-order democratic tick with label part W.

Searched: registry find Eichler -> CRY-552 (day = Eichler, E9 and E12 link 1), CRY-1010, CRY-972, CRY-968, CRY-985. seen.py on the same words: nothing newer. New here: the four per-link ticks together, their group, the democratic obstruction.

## Results (run.py, exact integers, ~1 minute; out.txt, results.json)
All "exact" = integer matrices in the split basis (E8 simple roots, n_1..n_4); by hand = the lemma in item 3.
1. beta_j = -n_j - theta has norm 2 and beta_{j+1} = s_{10+j} beta_j, so each is a real root (Weyl image of e9). T_j = s_{beta_j} s8 s7 s6 s1 s5 s3 s2 s4 (hub first), T_1 = the E9 tick. Isometry, det -1. T_j alpha = W alpha + g(alpha) n_j for all 240 roots, the same gain function for every j (values -2:1, -1:56, 0:126, 1:56, 2:1; g(alpha) = <alpha, v>, v = -(2,3,4,5,4,3,2,1) in root coordinates), sum of 30 gains = -f. T_j n_j = n_j, T_j n_k = n_k + n_j + theta (k != j). T_j^30 = E(n_j, B_A) with E(n,v)x = x + <x,n>v - <x,v>n - (1/2)<v,v><x,n>n, B_A = -b, b = (3,6,8,15,10,6,3,1): alpha -> alpha - f n_j; n_j -> n_j; n_k -> n_k + b + 15 n_j. Infinite order.
2. FAILED: T_i T_j^-1 is not a shift. It equals s_{beta_i} s_{beta_j}, a rotation of ORDER 3 (beta_i.beta_j = 1, the four betas are the roots e_i - e_0 of A4, <s_beta> = S_5, order 120). It fixes the 126 roots with <alpha,theta> = 0 and sends theta -> -theta - 2 n_j. T_i^-1 T_j likewise order 3. [T_i,T_j] is an involution (char poly (x-1)^10 (x+1)^2), not 1. sigma T_j sigma^-1 = T_sigma(j) for all 24 link permutations (sigma fixes E8). K = s12 s11 s10 is the link 4-cycle n_j -> n_(j-1), K T_j K^-1 = T_K(j), C_12 = K T_1 and (C_12)^4 = T_1 T_2 T_3 T_4 (first applied first): the twelve-turn is the four per-link ticks taken in a cycle. <T_1..T_4> contains the pure link A_4 (order 12, words of length 4); no pure odd link permutation up to word length 7 (303600 elements). Days of different links do not commute.
3. Isometries with label part W: by hand, image of x isotropic in L (signature (3,1)) so rank 1: w = E(n,v)(W + M), n primitive null in L, v in E8, M in O(L). Commuting with a link permutation sigma and g != 0 needs sigma n = n; the 4-cycle, A_4 or S_4 force n ~ N = sum n_j, <N,N> = -12, not null: none. g = 0: M = +-1 (integrality), w = W + (+-1), finite order 30, no gain. Products E(n_1,v)..E(n_4,v): infinite order, spectral radius 77.3 (v = theta) and 1.0e5 (v = b); E(n_1,b), E(n_2,b) do not commute.
4. T_j(E8) is another E8 of a decomposition of the same type, E12 = T_j(E8) + T_j(L): T_1^k(E8), T_1^k(L) are exactly the cuts (2,4,5,6), (1,4,5,6), (0,4,5,6) of the 35 for k = 1, 2, 3, then none (as CRY-968); T_2 gives (2,3,5,6); T_2 T_1 gives (1,2,5,6). T_1^30(E8) and T_1^10(E8) are not among the 35. A day on link 2 after a day on link 1 sends alpha to (alpha - f b) - f n_1 - 16 f n_2: E8 part of norm 2 + 32 f^2 (not a root), link norm -32 f^2, total 2. After four days 1,2,3,4 the E8 part has norm ~3e6.
5. The link block D_j (shear n_k -> n_k + n_j) is not multiplicative, T_j does not preserve E8, so no induced action on L/E8; the tick shifts the place by n_j AND the label by theta per step. T_j^30(e + m) = (e - <m,n_j> b) + (m - [<e,B_A> + 15<m,n_j>] n_j): label shifted by <m,n_j> per unit of the place's pairing with link j; quadratic term -15<m,n_j> n_j. Verified on 300 random states.

## Expectations
Held: gain along n_j only, T^30 an Eichler transformation, no finite-order democratic tick. Failed: T_i T_j^-1 is a pure shift (it is an order-3 rotation acting on E8 labels); commutators identity (they are involutions); T_j^30 treats the other links as a pure shift (they pick up b and 15 n_j).
## Slips
Sign of Eichler on first try (E(n,v) = E(-n,-v)); formula for the state check sign fixed. Cut match first tried with both g and g^-1 (ambiguous); kept the convention fixed by the link-set test.
## Limits
Odd pure link permutations beyond word length 7 not excluded; structure of <T_1..T_4> beyond A_4 not determined; cuts' E8 copies as in lib_batch8.cuts_all.
