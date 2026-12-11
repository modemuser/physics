"""run1643 part 3: third law on the net with the exact two-body solution (run 1636's cluster solver, here with unequal q).
Writes results_part3.json"""
import sys, json, numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from partA import Gl, G0, SIG
kappa = 3 * G0 - 2
def cluster_solve_q(bodies, qs, T=1.0):
    """bodies: doubled coords; qs: dict body->q (each its own marking chance). Same equations as run1636's cluster_solve."""
    bset = [tuple(b) for b in bodies]
    Z = set(bset)
    for b in bset:
        for sg in SIG: Z.add(tuple(np.array(b) + sg))
    Z = sorted(Z); ix = {z: i for i, z in enumerate(Z)}; n = len(Z)
    s = {z: (1 - qs[z] if z in qs else 1.0) for z in Z}
    D = np.zeros((n, n))
    for z in Z:
        for sg in SIG:
            y = tuple(np.array(z) + sg)
            sz = s[z]; sy = s.get(y, 1.0)
            if sz == 1 and sy == 1: continue
            den = 1 - sz * sy / 4
            D[ix[z], ix[y]] += sy / 16 / den - 1 / 12
            D[ix[z], ix[z]] += sy * sz / 32 / den - 1 / 24
    Gm = np.array([[Gl(np.array(a) - np.array(b)) for b in Z] for a in Z])
    In = np.linalg.solve(np.eye(n) - 1.5 * Gm @ D, T / 2 * np.ones(n))
    return dict(Z=Z, ix=ix, In=In, delta=D @ In, s=s, T=T)

def Ufield(sol, x, subset=None):
    """U = 2u = -6 sum_z delta_z G(x - z)/T over the source places (all, or a subset list)."""
    x = np.array(x)
    tot = 0.0
    for z, dl in zip(sol['Z'], sol['delta']):
        if subset is not None and z not in subset: continue
        tot += dl * Gl(x - np.array(z))
    return -6 * tot / sol['T']

def cluster_of(b):
    return {tuple(b)} | {tuple(np.array(b) + sg) for sg in SIG}

def one_body_m(q):
    sol = cluster_solve_q([(0, 0, 0)], {(0, 0, 0): q})
    return q * sol['In'][sol['ix'][(0, 0, 0)]]

if __name__ == '__main__':
    out = []
    for qA, qB in [(1.0, 1.0), (1.0, 0.1), (0.5, 0.05), (1.0, 0.01)]:
        mA1 = one_body_m(qA); mB1 = one_body_m(qB)
        MA1 = 12 * mA1 / np.pi; MB1 = 12 * mB1 / np.pi
        for dcube in (2, 4, 8, 16):
            xB = (2 * dcube, 0, 0)
            sol = cluster_solve_q([(0, 0, 0), xB], {(0, 0, 0): qA, xB: qB})
            mA = qA * sol['In'][sol['ix'][(0, 0, 0)]]; mB = qB * sol['In'][sol['ix'][xB]]
            CA = cluster_of((0, 0, 0)); CB = cluster_of(xB)
            QA = sum(dl for z, dl in zip(sol['Z'], sol['delta']) if z in CA)
            QB = sum(dl for z, dl in zip(sol['Z'], sol['delta']) if z in CB)
            # discrete gradient along the axis at each body's place (step 1 cube = doubled 2), field of the OTHER cluster only
            def dU(sub, x):
                xp = (x[0] + 2, x[1], x[2]); xm = (x[0] - 2, x[1], x[2])
                return (Ufield(sol, xp, sub) - Ufield(sol, xm, sub)) / 2.0
            gA_at_B = dU(CA, xB)         # d/dx of U_A at B (cube units), negative (U falls away from A)
            gB_at_A = dU(CB, (0, 0, 0))  # d/dx of U_B at A, positive
            F_on_B = -mB * gA_at_B       # passive charge = own marking rate m
            F_on_A = -mA * gB_at_A
            # alternative: unit passive charge (a test body of fixed nu would feel -nu * gradient): ratio of the fields themselves
            MA = 12 * mA / np.pi; MB = 12 * mB / np.pi
            dM = 12 * (mA + mB) / np.pi - MA1 - MB1
            out.append(dict(qA=qA, qB=qB, d=dcube, mA=mA, mB=mB, mA_single=mA1, mB_single=mB1, QA_over_minus2mA=QA / (-2 * mA), QB_over_minus2mB=QB / (-2 * mB),
                            F_on_B=F_on_B, F_on_A=F_on_A, ratio_F_B_over_F_A=F_on_B / F_on_A,
                            pointlike_prediction=(MA1 * MB1 / dcube ** 2) * 0 + MA * MB / dcube ** 2 * 0,
                            gradU_A_at_B_over_MA_over_d2=gA_at_B / (-MA / dcube ** 2), gradU_B_at_A_over_MB_over_d2=gB_at_A / (MB / dcube ** 2),
                            dM=dM, dM_times_d_over_MA1MB1=dM * dcube / (MA1 * MB1), fall_A=mA / mA1 - 1, fall_B=mB / mB1 - 1))
            r = out[-1]
            print({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}, flush=True)
    json.dump(out, open('<local-path>', 'w'), indent=1)
