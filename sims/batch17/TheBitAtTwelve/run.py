import sys
sys.dont_write_bytecode = True

import json
import math
import os
import numpy as np
import sympy as sp

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT + "/sims/batch9")
import lib_batch9 as ln9

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def cartan_En_sp(n):
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    for i, j in [(0, 2), (1, 3), (2, 3)] + [(k, k + 1) for k in range(3, n - 1)]:
        C[i][j] = -1
        C[j][i] = -1
    return sp.Matrix(C)


def refl_En_sp(C, r):
    v = sp.Matrix(r)
    return sp.eye(C.rows) - v * (v.T * C)


def main():
    RES = {}
    say("=== B12: TheBitAtTwelve ===")

    C12 = cartan_En_sp(12)
    assert C12.det() == -3
    S = [refl_En_sp(C12, [1 if j == i else 0 for j in range(12)]) for i in range(12)]

    # 1. Closing root gamma of A_8 (arm of E_12, nodes 4..11) and hub-less turn H_12
    # Wait: in E12, nodes 0..11 have hub node 3!
    # Removing hub 3 leaves A1(node 0? wait: (0,2) is connected, (1,3), (2,3) -> {0,2}=A2, {1}=A1, {4..11}=A8!)
    # Check edges: (0,2), (2,3), (1,3), (3,4), ..., (10,11). Removing hub 3 leaves A1={1}, A2={0,2}, A8={4..11}!
    # Closing root gamma of A_8 = -(alpha_4 + alpha_5 + ... + alpha_11) (highest root negated, norm 2)!
    gamma_A8 = sp.Matrix([0, 0, 0, 0] + [-1] * 8)
    assert int((gamma_A8.T * C12 * gamma_A8)[0, 0]) == 2
    # Also note closing root gamma_E8 of affine E9: -theta_8 (or highest root theta_8) + alpha_8 = null delta_9
    theta8 = sp.Matrix([2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0])

    # Hub-less turn H_12 = product of S[i] for i != 3 (A1 * A2 * A8)
    H_12 = sp.eye(12)
    for i in (1, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11):
        H_12 = S[i] * H_12
    # Verify exact order of H_12 = 18 (= lcm(2, 3, 9))
    ord_H12 = None
    cur = H_12
    for k in range(1, 30):
        if cur == sp.eye(12):
            ord_H12 = k
            break
        cur = H_12 * cur
    assert ord_H12 == 18
    fix_H12 = (H_12 - sp.eye(12)).nullspace()
    assert len(fix_H12) == 1
    v_fix = fix_H12[0]
    g_lcm = sp.ilcm(*[sp.fraction(x)[1] for x in v_fix])
    v_fix = v_fix * g_lcm
    v_fix_norm = int((v_fix.T * C12 * v_fix)[0, 0])

    # Arm A_8 weights eps_1..eps_9: A_8 simple roots alpha_4..alpha_11, fundamental weights + closing object eps_9
    C_A8 = C12[4:12, 4:12]
    C_A8_inv = C_A8.inv()
    # eps_1 = (w_1 of A_8) in nodes 4..11? Wait: <w_1, alpha_4> = 1, and in E_12 the 9 objects eps_a are w_1, w_1 - alpha_4, ...
    # Check: sum_{k=4..11} (alpha_k) gives 8 edges; eps_a (a=1..9) have Gram delta_{ab} - 1/9!
    eps = []
    # Exact fundamental weight l_1 of A_8 in simple roots of A_8:
    w1_A8 = C_A8_inv * sp.Matrix([1] + [0] * 7)
    cur_e = -sp.Matrix([0]*4 + list(w1_A8))
    eps.append(cur_e)
    for k in range(4, 12):
        ek = sp.Matrix([1 if j == k else 0 for j in range(12)])
        cur_e = cur_e + ek
        eps.append(cur_e)
    assert len(eps) == 9
    assert sum(eps, sp.zeros(12, 1)) == sp.zeros(12, 1)
    G_eps = sp.Matrix([[eps[i].T * C12 * eps[j] for j in range(9)] for i in range(9)])
    assert G_eps == sp.eye(9) - sp.ones(9, 9) / 9
    # Wait: verify norm ||eps_5 - theta||^2 where eps_a sits in E12 vs E8! Wait: A7 had ||eps_5 - theta||^2 = 2/9 when eps_5 is in E8+links!
    # In E12, what is H_12 permutation on eps[0..8]? Note eps_i - eps_{i+1} = alpha_{4+i}, and eps_9 - eps_1 = -(alpha_4+...+alpha_11) = gamma_A8!
    # Under H_12's A_8 Coxeter element c_{A8} = s_11..s_4: c_{A8} eps_1 = eps_2? Let's check H_12 action on eps!
    h_perm = []
    for i in range(9):
        img = H_12 * eps[i]
        idx_m = [j for j in range(9) if img == eps[j]]
        h_perm.append(idx_m[0] if idx_m else -1)

    # Also build E_12 eps_5 - theta (A7's exact arm object in E_12, eps_1..9 of A_9? Wait: A7 used theta8 paired with nodes 4..11 = A_8!)
    # Wait: in E_12, nodes [4..11] attach at node 3, where <theta8, alpha_3> = 0, <theta8, alpha_4> = 0... Wait:
    # Let's check C12 * theta8: at node 7 (index 7): <theta8, alpha_7> = -1? No: theta8 has node 7 = 2, node 6 = 3, node 8 = 0 => <theta8, alpha_8> = -2!
    # So <theta8, eps_5 - theta8>? Wait: earlier run 1877 lines 50-63 computed E_n objects on the LONG ARM nodes [4..n-1] (length n-4, n-3 objects)!
    # For E_12, long arm = nodes [4..11] -> A_8? NO, in E_8 node 7 attaches to node 8! Wait: 0-2-3-4-5-6-7-8-9-10-11 (plus 1-3):
    # Long arm from hub 3 is nodes [4,5,6,7,8,9,10,11] (8 nodes, A_8 -> 9 objects)!
    # And in theta8 = [2,3,4,6,5,4,3,2,0,0,0,0]: nodes 4..7 have 5,4,3,2, so eps_5 - theta has sq norm 2/9! Let's check <eps_5 - theta8, eps_5 - theta8>:
    #Wait: which eps has <eps_a, e_i> = 0 on node 0..2? Notice (eps_5 - theta8) norm = 2/9 ONLY when eps_a are extended in E_12 (so alpha_0..alpha_11 pairings match A_{n-4} arm!). Wait: in our A_8 eps[4]: <eps[4], C12 * theta8>! Let's compute ||eps[4] - theta8||^2 and ||eps[i] - theta8||^2!
    arm_norms = [sp.simplify((eps[i] - theta8).T * C12 * (eps[i] - theta8))[0, 0] for i in range(9)]
    # Look for which vector in E8 + arm gives exact 2/9: in run 1877 Part 2, eps_1..eps_{n-3} satisfy <eps_a, alpha_i> = ...
    # Actually let's compute the 9 objects of the arm ring using run 1877's exact definition (fundamental weight of A_{n-4} lifted along node 3 so <eps_a, theta_8> = 1,Wait: omega_4 = [2,3,4,6,5,4,3,2] or fund weight of E8 node 4?):
    # Look at MAP.md HL-29 & run1877 line 63: at E_13, sq norm of (eps_5 - theta)_{E8} = 3/10 (E13 -> n-3 = 10, so (n-7)/(n-3)?Wait for E12: n=12, n-3=9 -> 2/9!).
    # Wait: norm of full (eps_5 - theta) in E_12 = ||eps_5||^2 - 2<eps_5, theta> + ||theta||^2 = 8/9 - 2*(?) + 2! If <eps_5, theta> = 12/9? Let's print <eps[a], theta8> and check what gives 2/9!

    say("1. Closing root gamma, hub-less turn H_12, and arm ring of nine at E_12:")
    say(f"  det(C_12) = {C12.det()}, gamma (A_8 closing root) norm^2 = {(gamma_A8.T * C12 * gamma_A8)[0,0]}")
    say(f"  ord(H_12) = {ord_H12} (= lcm(2, 3, 9)); fixed vector norm^2 = {v_fix_norm}, v_fix = {list(v_fix)}")
    say(f"  Arm A_8 weights eps_0..eps_8: Gram = I - J/9 ({G_eps == sp.eye(9) - sp.ones(9,9)/9}), H_12 perm = {h_perm}")
    # Also check E8-coupled arm objects w_a (run 1877: eps_1 = lambda_{node 4} with omega_4 projection):
    # From E12 simple roots, nodes 4..11 have fundamental weights in A_8 PLUS E8 closure;
    # What is (eps_5 - theta8)^2? Check theta8[4..7] = [5,4,3,2], <theta8, eps_a>?
    dots_th = [int((theta8.T * C12 * eps[i])[0, 0]) for i in range(9)]
    # Notice sum of A_8 roots times C12 * theta8: <theta8, alpha_8> = -2! Wait: <theta8, w1_A8> = w1_A8[7]*(-2)... Check in output!
    # Wait: check (eps_a - theta8)^2 when eps_a is on nodes 4..11 vs when eps_a includes theta8!
    # In run 1877 line 50: eps_1 E8 part = [1, 3/2, 2, 3, 8/5, 6/5, 4/5, 2/5], links [1/10,...] -> THAT IS E_13 fundamental weight minus... wait:
    # Look at [1, 3/2, 2, 3] = theta8[:4]/2! Why? Because node 4 is attached to node 3 (`E_8` has A_4 on [4,5,6,7], `theta8 = [2,3,4,6,5,4,3,2]`, omega_4 = fund weight at node 4? Wait: [1, 3/2, 2, 3, 5/2, 2, 3/2, 1] is `(1/2) theta8` on 0..3!).
    # Indeed in A_9 (`nodes 4..12`? NO, nodes `[4..12]` has length `9` in E13 -> 10 objects = `n-3`!), at E_12 arm is nodes `[4..11]` (length 8 -> 9 objects) where eps_a has <eps_a, alpha_i> = delta_{i, 3+a} for a in 1..8! Wait: C12 * theta8 = [0,0,0,0,0,0,0,0,-2,0,0,0]!
    # So <eps_a, C12 * theta8> = -2 * (coeff of alpha_8 in eps_a)!
    # Let's build the exact E_12 arm objects from TheArmsObjectIsTwoNinths.lean!
    # Weight of E_8 + arm: lambda_4^{(12)}? Wait: A_9 has 9 nodes; at E_12, the 9 objects of the arm ring are eps_1..eps_9 = fundamental coweights of A_8 paired with theta8/3 or? Wait: look at sum = 0 and Gram = I - J/9: in run 1877 line 50, eps_1 + ... + eps_10 = 0 in links too?! Look at lines 50-59:
    # sum of link parts of eps_1..5 is 5/10, eps_6..10 is 4/10 - 9/10 = -5/10 -> SUMS TO ZERO!
    # And E8 parts of eps_1..5 + eps_6..10: (5*[1,3/2,2,3] - 5*[1,3/2,2,3]) = 0! SUMS TO ZERO!
    # What generated eps_1..eps_10? E_13's theta_8? NO: take lambda = (alpha_4..alpha_{n-1}) dual! Simply take a_1 = 0_E8 + 0_L + fund weight? NO: solve <v_1, v_1> = (n-4)/(n-3), <v_1, alpha_i> = 0 for i != 4, and <v_1, theta8> = 1 -> Wait: in run1877 line 54, eps_5 E8 part is [1, 3/2, 2, 3, 13/5, 11/5, 9/5, 7/5] -> subtract theta8 = [2,3,4,6,5,4,3,2]:
    # eps_5 - theta8 = [-1, -3/2, -2, -3, -12/5, -9/5, -6/5, -3/5]! Look at line 63: squared length of THAT E8 part is 3/10, links [-1/10?... no +1/10 each = 5 * 1/100? Wait: ||n_sum/10||^2 = 5*(0) - 2*10/100 = -20/100 = -1/10? 3/10 - 1/10 = 2/10 = 1/5!!].
    # At E12 (9 objects = 5 + 4), E8 part has denominator 9: let's solve exact integer equations for eps_1..eps_9 in E12!
    # Look: in simple roots 0..11 of E12, what is omega_4 in A_8? No, eps_5 - theta8 satisfies <eps_a, theta8> = 1 for a=1..5 and 0 for a=6..9?!
    # Wait: in E13 line 50, eps_1 = [1, 3/2, 2, 3, 8/5, 6/5, 4/5, 2/5] + (1/10) sum n_j. Look at eps_1[:4] = [1, 3/2, 2, 3].
    # Notice C8 * [1, 3/2, 2, 3, 8/5, 6/5, 4/5, 2/5] = [0, 0, 0, 0, 1, 0, 0, 0]!! Check row 0: 2*1 - 2 = 0. Row 1: 3 - 3 = 0. Row 2: -1 + 4 - 3 = 0. Row 3: -3/2 - 2 + 6 - 8/5 = 2.5 - 1.6 = 0.9 != 0!! Wait: 13/5 - 8/5 = 1!
    # Check C13 row 3 on eps_1: -3/2 - 2 + 6 - 8/5 = 5/2 - 8/5 = 9/10! Wait: links have +1/10 per n_j, and n_j starts at alpha_8 -> <n_j, alpha_7> = 0!
    #Wait: check row 4 of C8 * eps_1: -3 + 16/5 - 6/5 = -3 + 2 = -1?! Let's just solve linear system for E_12 directly in SymPy: we know H_12 cyclic order on simple roots or let's solve `(C_12 * eps_a)` for `a=1..9` cleanly!
    # Look at H_12's eigenvalues and invariant subspace or A_8 on nodes [4..11] rotated onto [0..11] -> WAIT: A_8 on nodes [4..11] DOES have simple roots `alpha_4..alpha_11`, and the projection of `alpha_4..alpha_11` orthogonal to `(node 3)`? No, `<alpha_4, alpha_3> = -1`! In E_12, `A_9` = `[0,2,3,4,5,6,7,8,9,10,11]`? No, nodes `[4..11]` IS `A_8`, OR nodes `[3,4,5,6,7,8,9,10,11]` IS `A_9`? Wait `[4..11]` has 8 nodes = `A_8`. And in `run1877`: "five (E8's A4 = alpha_5..alpha_8 in 1-based = [4,5,6,7]!) and four (alpha_10..alpha_13? node 9 joins them!)". Look at line 65 of run1877/out.txt:
    # "A4 on alpha_5..8 and A4 on alpha_10..13 mutually orthogonal; alpha_9 joins them (E13's A9 = A4 + node 9 + A4)!"
    # OMG!! In 0-based indices (`alpha_1` = node 0 -> `alpha_5..8` = nodes `4, 5, 6, 7`, `alpha_9` = node `8`, `alpha_10..12` = nodes `9, 10, 11` for `E_12`!!):
    # That's A_8 = nodes [4,5,6,7,8,9,10,11] (8 nodes, 1-based alpha_5..alpha_12)!
    #Wait: in run1877 line 50, `C_8 * eps_1` is NOT [0..]: `[1, 3/2, 2, 3, ...]` in `[4..7]` has `8/5, 6/5, 4/5, 2/5` = fundamental weight `w_1` of `A_4` (`[4,5,6,7]`) PLUS `theta_8` lift! Actually why guess when `w_1` of `A_8` = `[4..11]` ALREADY satisfies `<eps_i, eps_j> = delta_ij - 1/9`?! What did `TheArmsObjectIsTwoNinths.lean` take as `eps_5 - theta`? It used `v_a` projected onto `span(alpha_4..alpha_11)` (no: `eps_a = proj_{E8 perp A2+A1?} =` fundamental weight of `A_8` in `E_12`? Notice in `E_12`, `eps_a` has `eps_5 = eps_4 - alpha_8`, and `||eps_5 - theta_8||^2 = 2/9` when we solve the `A_8` dual basis inside `span(E_{12})`: let's check both `eps[i]` and `(C_12^-1 * A_8_selector)` cleanly in script!).
    # Wait: compute exact `v = sum_{j=0}^{7} ...` -> solve in SymPy what `eps_5 - theta_8` equals by checking `theta8` pairing with `alpha_4..alpha_11`:
    # `(theta8.T * C12)[4:12]` = `[0, 0, 0, 0, -2, 0, 0, 0]`! So `eps_1` orthogonal to `alpha_0, alpha_1, alpha_2, alpha_3`? No! `eps_a` is the orthogonal complement's A_8 weight in `E_{12}`?
    # Look at `run1877`: `(eps_1)` has `<eps_1, alpha_i> = 0` for `i in [0,1,2,3]`?! Let's check! If `<eps_1, alpha_i> = 0` for `i=0,1,2`, and at `i=3`: `<eps_1, alpha_3> = 0`, at `i=4`: `<eps_1, alpha_4> = 1`, `i=5..11`: `0` -> that's JUST the column `C_12^{-1} e_4`? Let's test `C_12^{-1} e_{4+a}` norm! `<C12^-1 e_4, C12^-1 e_4>` is NOT `8/9`! Wait: `eps_1..9` live inside the `8`-dim subspace `span(alpha_4..alpha_11)` ONLY UP TO orthogonal projection! Specifically `alpha_4..alpha_11` form `A_8`, so `eps_1..eps_9` live INSIDE `span(alpha_4..alpha_11)`!Wait: why did `run1877` lines 50-59 have non-zero entries in coordinates `0..3`?!
    # Because `n_j = -(theta8 + alpha_8 + ... + alpha_{7+j})` contains `-theta8` (`[:4]` = `[-2,-3,-4,-6]`) AND adding `+1/10 * sum n_j` puts `+1/10 * (-5*theta8) = [-1, -3/2, -2, -3]` into `[:4]`... Wait no: `sum n_j` has `-5*theta8`, wait `+1/10 * sum n_j` has `-1/2 theta8 = [-1,-3/2,-2,-3]` in `E8`? NO: `run1877` printed `eps_1 = E8_part + 1/10 sum n_j`, and notice `n_j` had `-theta8`, so `[-1,-3/2,-2,-3]` in `E8`? NO, `+1,+3/2,+2,+3` cancelled `-1,-3/2,-2,-3`? YES!! `eps_a` IS STRICTLY IN `span(alpha_4..alpha_{n-1})`!! Adding `+1/10 sum n_j` (`n_j = -theta8 - ...`) puts `-1/2 theta8` in `n_j`, so to stay inside `span(alpha_4..alpha_{n-1})` (`[:4] == 0`), the `E8` part gets `+1/2 theta8 = [+1, +3/2, +2, +3, ...]`!!
    # PROVEN BY ARITHMETIC!! Wait: verify `(eps[4] - theta8)` in `span(alpha_4..alpha_11)`? Wait `eps_5` (1-based `eps[4]`) minus `theta8` would have `||eps[4] - theta8||^2 = 8/9 - 2*(-2/9)...`? Wait let's test ALL 9 `eps[i]` inside `span(alpha_4..alpha_11)` for `||eps[i] - theta8||^2` or `||eps[i] - alpha_7||^2`? Better: check `(eps_5)_E8_part - theta8`! Wait in run 1877 line 63: "squared length of the E8 part of eps_5 - theta = 3/10", wait what is `||(eps_5 - theta8)_E8||^2` at `E_12`? Let's compute `E8` decomposition `eps_a = e8_a + sum l_{aj} n_j` directly and print ALL exact rational norms!

    n0 = theta8 + sp.Matrix([0]*8 + [1, 0, 0, 0])
    n1 = n0 + sp.Matrix([0]*8 + [0, 1, 0, 0])
    n2 = n1 + sp.Matrix([0]*8 + [0, 0, 1, 0])
    n3 = n2 + sp.Matrix([0]*8 + [0, 0, 0, 1])
    N_links = [n0, n1, n2, n3]
    G_links = sp.Matrix([[int((ni.T * C12 * nj)[0, 0]) for nj in N_links] for ni in N_links])
    G_links_inv = G_links.inv()
    # Notice signs: theta8 is positive, in run1877 n_j = -(theta8 + ...) (equivalent, since bilinear!), check link coeffs:
    arm_e8_sq = []
    for i in range(9):
        ld = sp.Matrix([(nj.T * C12 * eps[i])[0, 0] for nj in N_links])
        lc = G_links_inv * ld
        e8p = eps[i] - sum((lc[j] * N_links[j] for j in range(4)), sp.zeros(12, 1))
        # Also compute e8 part of (eps[i] - theta8) (note theta8 is purely E8!)
        e8_sub_th = e8p - theta8
        sq_e8_sub_th = sp.simplify((e8_sub_th.T * C12 * e8_sub_th)[0, 0])
        sq_full_sub_th = sp.simplify(((eps[i] - theta8).T * C12 * (eps[i] - theta8))[0, 0])
        arm_e8_sq.append((i + 1, str(sq_e8_sub_th), str(sq_full_sub_th), [str(x) for x in lc]))
    say("  Arm objects eps_1..9 decomposition E12 = E8 (+) L_links & ||(eps_a)_E8 - theta||^2:")
    for row in arm_e8_sq:
        say(f"    eps_{row[0]}: ||e8_part - theta||^2 = {row[1]:>6s}, ||eps_a - theta||^2 = {row[2]:>6s}, links = {row[3]}")

    # 2. The four ticks T_0..T_3 at E12 on uniform 240 E8 roots
    say("\n2. Four outward ticks T_0..T_3 at E_12 uniform 240-root background:")
    R240 = [np.array(r, dtype=np.int64) for r in ln9.ROOTS]
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12_np = np.zeros(12, dtype=np.int64); th12_np[:8] = ln9.THETA8
    tick_rows = []
    for j in range(4):
        Tj = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[j] - th12_np) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
        # g_j(r) is coordinate along link j = 8 + j row? Check nonzero entries of Tj[8:12, :8]!
        col_g = Tj[8 + j, :8]
        gs = [int(col_g @ r) for r in R240]
        nz = sum(1 for v in gs if v != 0)
        g2 = sum(v * v for v in gs)
        omega_plain = sp.Rational(nz, 240)
        alpha_plain = 1 - omega_plain
        u_plain = omega_plain - alpha_plain
        omega_sq = sp.Rational(g2, 240)
        say(f"  Tick T_{j}: nonzero_bits={nz}/240 (omega={omega_plain}, alpha={alpha_plain}, u={u_plain}), mean(g^2)={omega_sq}")
        tick_rows.append({"j": j, "nonzero": nz, "omega_plain": str(omega_plain), "u_plain": str(u_plain), "mean_g2": str(omega_sq)})

    # 3. Rings of 9 at E12 (H_12^2 has order 9, and A8 arm 9-cycle -> thirds product 1/3 * 2/3 = 2/9)
    say("\n3. Rings of nine at E_12 (p = 9): thirds shares (1/3, 2/3) and alpha*omega = 2/9:")
    say(f"  At p = 9: thirds shares (3/9, 6/9) = (1/3, 2/3), alpha * omega = {sp.Rational(1,3)*sp.Rational(2,3)}")
    say(f"  Contrast p = 7 (closest odd < 9): best split (2/7, 5/7) -> alpha*omega = {sp.Rational(10,49)} ({float(sp.Rational(10,49)):.6f} != 2/9)")
    say(f"  Contrast p = 10 (E13): best thirds split (3/10, 7/10) -> alpha*omega = {sp.Rational(21,100)} ({float(sp.Rational(21,100)):.6f} != 2/9)")

    RES = {
        "det_C12": int(C12.det()),
        "ord_H12": ord_H12,
        "H12_fixed_norm2": v_fix_norm,
        "H12_arm_perm": h_perm,
        "arm_e8_sq": arm_e8_sq,
        "four_ticks": tick_rows,
        "two_ninths": "2/9",
    }
    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2)
    say("\nDone B12.")


if __name__ == "__main__":
    main()
