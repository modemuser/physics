"""Run 2230, H-134: the fine structure of CRY-1978 (run 2187's results files, read only) against Dirac's EXACT levels.

Dirac: E_nj = M [1 + (alpha/(n - d_j))^2]^(-1/2), d_j = j + 1/2 - sqrt((j + 1/2)^2 - alpha^2), with the walk's inertial
mass M = tan m and alpha = g/pi = 1/(a_B tan m) (CRY-1569's coupling, put in). 2p_3/2 - 2p_1/2 = alpha^4 M/32 + O(alpha^6).
The walk's numbers: group centroids of run 2187 (way V: a phase per tick; way S: the mass angle), cut qc = 1.1.
Also read here: the 2s against 2p_1/2 (Dirac: degenerate), from the same files, levels labelled by L^2 and J^2.
New computation of the n = 3 splitting (1/n^3) was attempted with run 2187's solver copied here (fs_run.py) and stopped
twice at the memory cap (1.9 GB at L = 96, 1.54 GB at L = 80, k = 60 and 44): not reached.
"""
import json, math, os
R2187 = "<local-path>"
out = []
def say(s):
    print(s); out.append(s)

def Ed(n, j, a):
    k = j + 0.5; d = k - math.sqrt(k * k - a * a)
    return (1 + (a / (n - d)) ** 2) ** -0.5

# (way, a_B, m, walk split, control split): CRY-1978's statement, largest box, qc = 1.1
rows = [('V', 2, math.pi / 4, 0.005112, 0.004700), ('V', 3, math.pi / 4, 0.000948, 0.000902), ('V', 4, math.pi / 4, 0.000279, 0.000276),
        ('V', 3, 0.5, 0.004556, 0.004343), ('V', 3, 1.1, 0.000294, 0.000273),
        ('S', 2, math.pi / 4, -0.002166, -0.002004), ('S', 3, math.pi / 4, -0.000570, -0.000536), ('S', 4, math.pi / 4, -0.000205, -0.000199),
        ('S', 3, 0.5, -0.001706, -0.001652), ('S', 3, 1.1, -0.000211, -0.000192)]
say("2p_3/2 - 2p_1/2: walk (CRY-1978) against Dirac's exact levels with M = tan m, alpha = 1/(a_B tan m)")
for way, a, m, w, c in rows:
    M = math.tan(m); al = 1 / (a * M); D = M * (Ed(2, 1.5, al) - Ed(2, 0.5, al))
    say(f"  way {way} a_B={a} m={m:.3f} alpha={al:.4f}: Dirac {D:.3e} (alpha^4 M/32 = {al**4*M/32:.3e}); walk/Dirac = {w/D:+.3f},"
        f" control/Dirac = {c/D:+.3f}; (walk/Dirac) cos^2 m = {w/D*math.cos(m)**2:+.3f}")
say("  exponent of the split in a_B at m = pi/4 (way V): 2->3: %.3f, 3->4: %.3f; Dirac exact: 2->3: %.3f, 3->4: %.3f" % (
    math.log(0.005112 / 0.000948) / math.log(1.5), math.log(0.000948 / 0.000279) / math.log(4 / 3),
    math.log((Ed(2, 1.5, .5) - Ed(2, .5, .5)) / (Ed(2, 1.5, 1 / 3) - Ed(2, .5, 1 / 3))) / math.log(1.5),
    math.log((Ed(2, 1.5, 1 / 3) - Ed(2, .5, 1 / 3)) / (Ed(2, 1.5, .25) - Ed(2, .5, .25))) / math.log(4 / 3)))
say("  Dirac's 3p/2p split ratio (exact): alpha = 0.5: %.4f; alpha -> 0: 8/27 = %.4f" % (
    (Ed(3, 1.5, .5) - Ed(3, .5, .5)) / (Ed(2, 1.5, .5) - Ed(2, .5, .5)), 8 / 27))
say("")
say("2s_1/2 against 2p_1/2 (Dirac: degenerate), centroids by labels L^2 < 1 (s), J^2 < 2 (p_1/2), else p_3/2, n = 2 window")
for f in ['res_A4_V_L128_a2_m0.785_q1.1.json', 'res_A4_V_L128_a3_m0.785_q1.1.json', 'res_A4_V_L128_a4_m0.785_q1.1.json',
          'res_A4_S_L128_a3_m0.785_q1.1.json', 'res_A4_S_L128_a4_m0.785_q1.1.json']:
    d = json.load(open(os.path.join(R2187, f))); E1c = d['E1c']; g = {'s': [], 'p12': [], 'p32': []}
    for l in d['levels']:
        r = l['E'] / E1c
        if not (0.15 < r < 0.45): continue
        k = 's' if l['L2'] < 1 else ('p12' if l['J2'] < 2 else 'p32')
        g[k] += [l['E']] * l['mult']
    c = {k: sum(v) / len(v) for k, v in g.items()}
    fs = c['p32'] - c['p12']
    say(f"  {f.split('_q')[0]}: counts s {len(g['s'])}, p1/2 {len(g['p12'])}, p3/2 {len(g['p32'])};  2s - 2p1/2 = {c['s']-c['p12']:+.6f}"
        f" = {(c['s']-c['p12'])/fs:+.3f} of the p split ({fs:+.6f})")
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "out_h134.txt"), "w").write("\n".join(out) + "\n")
