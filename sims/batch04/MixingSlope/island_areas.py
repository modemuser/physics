"""Unclipped island area measurement for exact-MQ and LIB84-P linear slope islands."""
import math
import numpy as np
from scorer import score_exact_mass, lib84_score, F_U, F_D

# 1. Exact-MQ island around (0.0310, 0.2922), step 1e-4
re_g = np.round(np.arange(0.0295, 0.03251, 0.0001), 6)
im_g = np.round(np.arange(0.2895, 0.29451, 0.0001), 6)
da = 0.0001 * 0.0001
nh_ex = 0
bnd_ex = 0
re_hits_ex, im_hits_ex = [], []
for i, rx in enumerate(re_g):
    for j, iy in enumerate(im_g):
        c = rx + 1j * iy
        if score_exact_mass(1 + c * F_U, 1 + c * F_D)['hit']:
            nh_ex += 1
            re_hits_ex.append(rx); im_hits_ex.append(iy)
            if i in (0, len(re_g) - 1) or j in (0, len(im_g) - 1):
                bnd_ex += 1
area_ex = nh_ex * da
area_ex_2 = 2 * area_ex
frac_ex_2 = area_ex_2 / (math.pi * 0.25)
print(
    f"Exact-MQ island: {nh_ex}/{len(re_g)*len(im_g)} pts (boundary={bnd_ex}), "
    f"Re=[{min(re_hits_ex):.4f},{max(re_hits_ex):.4f}], Im=[{min(im_hits_ex):.4f},{max(im_hits_ex):.4f}], "
    f"single={area_ex:.3e}, doubled={area_ex_2:.3e}, frac(|c|<=0.5)={frac_ex_2:.3e}, "
    f"E[hits|k=28]={28*frac_ex_2:.3e}",
    flush=True
)

# 2. LIB84-P island around (0.0302, 0.2873), step 2e-4, unclipped box
re_p = np.round(np.arange(0.0280, 0.03251, 0.0002), 6)
im_p = np.round(np.arange(0.2800, 0.29501, 0.0002), 6)
dap = 0.0002 * 0.0002
nh_p = 0
bnd_p = 0
re_hits_p, im_hits_p = [], []
for i, rx in enumerate(re_p):
    for j, iy in enumerate(im_p):
        c = rx + 1j * iy
        ex = score_exact_mass(1 + c * F_U, 1 + c * F_D)
        if ex['chi2'] < 5000 and lib84_score(1 + c * F_U, 1 + c * F_D, 'P', polish=4)['hit']:
            nh_p += 1
            re_hits_p.append(rx); im_hits_p.append(iy)
            if i in (0, len(re_p) - 1) or j in (0, len(im_p) - 1):
                bnd_p += 1
area_p = nh_p * dap
area_p_2 = 2 * area_p
frac_p_2 = area_p_2 / (math.pi * 0.25)
print(
    f"LIB84-P island:  {nh_p}/{len(re_p)*len(im_p)} pts (boundary={bnd_p}), "
    f"Re=[{min(re_hits_p):.4f},{max(re_hits_p):.4f}], Im=[{min(im_hits_p):.4f},{max(im_hits_p):.4f}], "
    f"single={area_p:.3e}, doubled={area_p_2:.3e}, frac(|c|<=0.5)={frac_p_2:.3e}, "
    f"E[hits|k=28]={28*frac_p_2:.3e}",
    flush=True
)
