# Run 1726: Lean file FamilyStepShares (shares 2/3 : 1/3, product 2/9, three links, copy pairings)

Folder and file names were free (`ls`). Searched first: `registry.py find family step`, `find shares` (hits: runs 1723, 1724, 1716 records; no Lean file for the shares). Reproduced in `s.py` (sympy, coordinates of the Lean files) before writing Lean.

Predicted (coordinator): items 1 to 4 go through. Result: all went through, build passed first time (`lake build Physics.Storeys.FamilyStepShares`, 33 s). No sorry, axiom, native_decide.

Results (exact): <theta,theta> = 2, <theta,P theta> = <theta,P^2 theta> = 1; omega_6 = N theta, <omega_6,omega_6> = 12, <theta,omega_6> = 4; 3c = 3 theta - omega_6 = alpha_7 + 2 alpha_8, <3c,3c> = 6, <omega_6,3c> = 0; cleared shares 16 and 8 over 24. Ring points theta, P theta, P^2 theta: squared distance 6/9 = 2/3 from the centroid omega_6/3. The 2/9 is the circumradius^2 of the ACROSS triangle of the real orbit 0, theta, theta + P theta (across parts 0, c, c + Pc; 3u_i - s has norm 18, 18/81 = 2/9), i.e. across side^2 (2/3) divided by 3, equal to <theta,theta>/9. rho_29, rho_0, rho_1: P is the 3-cycle rho_1 -> rho_0 -> rho_29 -> rho_1; Gram [[2,1,1],[1,2,1],[1,1,2]]. Copies: 4 t_a pairings with rho_29, rho_0, rho_1: copy 1 (4,0,0), copy 3 (0,4,0), copy 2 (0,0,4), copy 4 (-4,-4,-4); T_4 = -omega_6; P T_1 = T_2 -> T_3 -> T_1.

Slip (coordinator's statement): rho_1 - rho_0 = -e8 and rho_29 - rho_1 = -e7 are simple roots (up to sign) but rho_0 - rho_29 = e7 + e8, not a simple root (it is the sum, the third A2 root). Stated so in the file.

Limits: shares over Q only as ratios of integer pairings (no Q-vector pairing); t_a are the stated vectors, not rebuilt from the sixteen roots; pairings only at k = 29, 0, 1; that 2/9 is a phase is NOT shown. Not added to Physics.lean; no registry, no commit.
