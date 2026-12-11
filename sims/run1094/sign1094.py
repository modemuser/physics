import math, numpy as np
src = open("two1094.py").read().split('print("U1/U2')[0]; exec(src)
c, s_ = math.cos(0.7), math.sin(0.7)
for name, b, b2 in (("b alone", [0.3 * c, 0, 0.3 * s_], [0.0, 0.0]), ("b' alone", [0, 0, 0], [0.2 * c, 0.2 * s_]), ("b against b'", [-0.3 * c, 0, -0.3 * s_], [0.2 * c, 0.2 * s_]), ("b along y, b' reversed", [0, 0.3, 0], [-0.2 * c, -0.2 * s_])):
    b = np.array(b, float); b2 = np.array(b2, float)
    print("%-26s split light %.0e, mass 0.3 %.0e; lengths %s" % (name, split(0.0, 0.0, b, b2, 0.0), split(0.3, 0.0, b, b2, 0.0), np.round(np.diag(table(0.0, 0.0, b, b2, 0.0)[1]), 4)))
