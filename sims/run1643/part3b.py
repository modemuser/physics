"""run1643 part 3b: which rule of marking keeps action = reaction when the passive charge is the walk's bare nu (= the body's single-body marks / G)?
Rules: 'fixed q' (a chance q per arriving tick: the old 'static cell', half the slope), 'meeting' (chance q0 * In/(T/2): proportional to the local arriving ticks, so marks ~ In^2).
Passive force on X in the field of the other (walk side, run 1643 part 1): F = nu_X * 4/(2+U)^2 * dU_other/dx, nu_X proportional to m_X(single body, same rule).
Writes results_part3b.json"""
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from part3 import cluster_solve_q, Ufield, cluster_of, SIG   # noqa (part3 runs its main when imported; guard below)
M_SINGLE = {}
def solve_rule(bodies, q0s, rule):
    q = {b: q0s[b] for b in bodies}
    for it in range(400):
        sol = cluster_solve_q(bodies, q)
        if rule == 'fixed': break
        if rule == 'meeting':
            qn = {b: q0s[b] * sol['In'][sol['ix'][b]] / 0.5 for b in bodies}
        else:   # 'beat': the body writes m_single * N(U of the others at its place)  (its own clock's beat rate)
            qn = {}
            for b in bodies:
                others = set().union(*[cluster_of(c) for c in bodies if c != b]) if len(bodies) > 1 else set()
                U = Ufield(sol, b, others) if others else 0.0
                target = M_SINGLE[(b if len(bodies) == 1 else None, q0s[b])] if False else M_SINGLE_BY_Q[q0s[b]]
                target = target * (2 - U) / (2 + U)
                qn[b] = min(1.0, target / sol['In'][sol['ix'][b]])
        q = {b: 0.5 * q[b] + 0.5 * qn[b] for b in bodies}
        if max(abs(qn[b] - q[b]) for b in bodies) < 1e-13: break
        if max(abs(qn[b] - q[b]) for b in bodies) < 1e-14: q = qn; break
        q = qn
    sol = cluster_solve_q(bodies, q)
    m = {b: q[b] * sol['In'][sol['ix'][b]] for b in bodies}
    return sol, q, m

M_SINGLE_BY_Q = {}
for qq in (1.0, 0.1, 0.5, 0.05):
    sl = cluster_solve_q([(0, 0, 0)], {(0, 0, 0): qq}); M_SINGLE_BY_Q[qq] = qq * sl['In'][sl['ix'][(0, 0, 0)]]
out = []
for rule in ('fixed', 'meeting', 'beat'):
    for q0A, q0B in [(1.0, 1.0), (1.0, 0.1), (0.5, 0.05)]:
        A0 = (0, 0, 0)
        _, qa1, ma = solve_rule([A0], {A0: q0A}, rule); mA1 = ma[A0]
        _, qb1, mb = solve_rule([A0], {A0: q0B}, rule); mB1 = mb[A0]
        for dc in (4, 8, 16, 32):
            xB = (2 * dc, 0, 0)
            sol, q, m = solve_rule([A0, xB], {A0: q0A, xB: q0B}, rule)
            CA = cluster_of(A0); CB = cluster_of(xB)
            def dU(sub, x):
                return (Ufield(sol, (x[0] + 2, x[1], x[2]), sub) - Ufield(sol, (x[0] - 2, x[1], x[2]), sub)) / 2.0
            gA = dU(CA, xB); gB = dU(CB, A0)
            UA_at_B = Ufield(sol, xB, CA); UB_at_A = Ufield(sol, A0, CB)
            F_B_bare = mB1 * 4 / (2 + UA_at_B) ** 2 * gA        # toward A (negative)
            F_A_bare = mA1 * 4 / (2 + UB_at_A) ** 2 * gB        # toward B (positive)
            F_B_written = m[xB] * gA; F_A_written = m[A0] * gB   # passive charge = what the body writes now (no chain factor)
            Rb = F_B_bare / F_A_bare; Rw = F_B_written / F_A_written
            out.append(dict(rule=rule, q0A=q0A, q0B=q0B, d=dc, mA=m[A0], mB=m[xB], mA1=mA1, mB1=mB1, qA=q[A0], qB=q[xB],
                            fall_A=m[A0] / mA1 - 1, fall_B=m[xB] / mB1 - 1, U_A_at_B=UA_at_B, U_B_at_A=UB_at_A,
                            R_bare_passive=Rb, R_written_passive=Rw, violation_bare=(Rb + 1), violation_over_UBA_minus_UAB=(Rb + 1) / (UB_at_A - UA_at_B) if abs(UB_at_A - UA_at_B) > 1e-12 else None))
            print({k: (round(float(v), 7) if v is not None and not isinstance(v, str) else v) for k, v in out[-1].items()}, flush=True)
json.dump(out, open('<local-path>', 'w'), indent=1)
