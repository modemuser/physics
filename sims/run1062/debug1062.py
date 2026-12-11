"""Run 1062, debug: beat_read, beat by beat: the body's gain against sum(src x D Uread), and the field's gain."""
import math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src_code = open(os.path.join(HERE, "beat1062.py")).read().split("OUT = {}")[0]
exec(src_code)
specs = [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)]; th0 = math.acos(c0)
bodies = [list(packet(m, th0, p0, x)) + [m] for m, p0, x in specs]
Uold = np.zeros(N); Ucur = Uold.copy(); Pf_prev = 0.0; TOT = []; PB = []
for beat in range(1200):
    Uread = Ucur; Pb0 = sum(momentum(b[0], b[1]) for b in bodies); src = np.zeros(N); gains = []
    for sg in (1, -1):
        new = []; s = np.zeros(N); pred = 0.0
        for (R, L, m) in bodies:
            th, dth = angles(Uread, m, sg); ov = 2 * np.real(np.conj(R) * L); s += -dth * ov
            pred += -float((D(th) * ov).sum())
            new.append(list(step(R, L, th)) + [m])
        Pb1 = sum(momentum(b[0], b[1]) for b in new); gains.append((Pb1 - sum(momentum(b[0], b[1]) for b in bodies), pred, float((s * D(Uread)).sum())))
        bodies = new; src += s
    U1 = np.roll(Uread, 1) + np.roll(Uread, -1) - Uold + 2 * g * src; U2 = np.roll(U1, 1) + np.roll(U1, -1) - Uread
    Pf = -float((U2 * D(U1)).sum()) / (2 * g); Pf_mid = -float((U1 * D(Uread)).sum()) / (2 * g)
    if beat in (300, 600, 900, 1100):
        print('beat %d: gain - D(angle) form: %+.3e %+.3e; D(angle) form - slope form: %+.3e %+.3e; body gain + field gain in this beat: %+.3e; field gain %+.3e' % (beat, gains[0][0]-gains[0][1], gains[1][0]-gains[1][1], gains[0][1]-gains[0][2], gains[1][1]-gains[1][2], gains[0][0]+gains[1][0]+(Pf-Pf_prev), Pf-Pf_prev))
    if False:
        print("beat %3d: step gains %+.3e %+.3e; from D(angle) x overlap %+.3e %+.3e; from slope x overlap x DU %+.3e %+.3e" % (beat, gains[0][0], gains[1][0], gains[0][1], gains[1][1], gains[0][2], gains[1][2]))
        print("          field: gain to the middle %+.3e (minus sum src DU: %+.3e); second field step changes it by %+.3e" % (Pf_mid - Pf_prev, -float((src * D(Uread)).sum()), Pf - Pf_mid))
    Pf_prev = Pf; Uold, Ucur = U1, U2
    pb = [momentum(b[0], b[1]) for b in bodies]; TOT.append(sum(pb) + Pf); PB.append(pb)
TOT = np.array(TOT); PB = np.array(PB); moved = np.abs(PB - PB[0]).max()
print('whole run: momentum moved %.5e; total changes by at most %.2e of it; at beat %d' % (moved, np.abs(TOT - TOT[0]).max() / moved, int(np.abs(TOT - TOT[0]).argmax())))
for b in (0, 1, 5, 50, 300, 600, 900, 1199):
    print('  beat %4d total - start %+.3e' % (b, TOT[b] - TOT[0]))
