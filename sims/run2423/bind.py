import numpy as np
from scipy.optimize import brentq
from physics import config
from physics.nuclei import few_body as F, spin_isospin as SI
MC2, BD = 938.92, 2.2246            # measured, passed here only
s = 0.25
def obs_ground(A, Z):
    st = SI.states(A, Z); H = sum(2 * (-27 * E + 30 * D) for E, D in st.operators)
    return -np.linalg.eigvalsh(H.toarray())[0] / len(st.pairs) / 900
mach = lambda A, Z: (30 * (1 - s) + s * SI.ground_pull(A, Z)[0]) / 30
obsv = lambda A, Z: (1 - s) + s * obs_ground(A, Z)
for name, pull in (("machine pulls", mach), ("observer pulls", obsv)):
    for d in (30, 60, 15, 4):
        kappa = MC2 / d
        try:
            xd = brentq(lambda x: F.gain(2, x, 400) * kappa - BD, 0.71, 3.0)
        except ValueError:
            print(name, d, 'no deuteron pin in range'); continue
        x3 = xd * pull(3, 1) / pull(2, 1)
        bt = F.gain(3, x3, 50) * kappa
        light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * F.mean_inverse_distance(3, x3, 50) * kappa
        print(f"{name:15s} kappa=mc2/{d:<3d} x_d={xd:.4f} triton {bt:.3f} helium-3 {bt-light:.3f}   (measured 8.482, 7.718)")
