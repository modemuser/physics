"""Run 1094 follow-up: when do two directions at a site split the spin states?"""
import sys, io, contextlib, math
import numpy as np
src = open("two1094.py").read().split('print("U1/U2')[0]; exec(src)
c, s_ = math.cos(0.7), math.sin(0.7)
for name, b, b2 in (("b along y, b' in x-z (at right angles)", [0, 0.3, 0], [0.2 * c, 0.2 * s_]), ("b in x-z at right angles to b'", [-0.3 * s_, 0, 0.3 * c], [0.2 * c, 0.2 * s_]),
                    ("b along b'", [0.3 * c, 0, 0.3 * s_], [0.2 * c, 0.2 * s_]), ("b in x-z, 45 degrees from b'", [0.3 * math.cos(0.7 + math.pi / 4), 0, 0.3 * math.sin(0.7 + math.pi / 4)], [0.2 * c, 0.2 * s_]),
                    ("b tilted out of the plane", [0.2, 0.2, 0.1], [0.2 * c, 0.2 * s_])):
    b = np.array(b, float); b2 = np.array(b2, float); be = np.linalg.norm(b); be2 = np.linalg.norm(b2); v2 = np.array([b2[0], 0, b2[1]]) / be2
    for th in (0.0, 0.2):
        M, g = table(0.0, th, b, b2, 0.0); want = math.cos(th) ** 2 * (np.eye(3) - math.sin(be) ** 2 * np.outer(b, b) / be ** 2 - math.sin(2 * be2) ** 2 * np.outer(v2, v2))
        print("%-42s dwell %.1f: table against the sum %.1e; split light %.0e, mass 0.3 %.0e" % (name, th, np.abs(g - want).max(), split(0.0, th, b, b2, 0.0), split(0.3, th, b, b2, 0.0)))
