"""Run 2313: masses and the nexus with the tick lifted to the signs (order 30), standing amplitudes carried by S^6."""
import numpy as np
from collections import Counter
from physics import particles as P
from physics.e8 import ROOTS, INDEX
from physics.particles import feynman as F, masses as MS
from physics.modem import lens

S = F.signed_tick(30)
H = MS.standing_higgs()
c = F.standing_amplitudes(H, 30, 6)
e = MS.select(lambda p: p.name == 'e'); L = MS.select(lambda p: p.name == 'L' and p.charge == -1)
place = [p.places[0] for p in e]
PHI = (1 + 5 ** .5) / 2

print('A. the plain day with the lifted tick, by ring mode (electron), standing amplitudes c (S^6-carried)')
for label, M in (('c_h = 1 (as before)', F.corner_matrix(H, True)), ('c_h carried by S^6', F.corner_matrix_with(c))):
    D = MS.day(M, tick=S)
    try:
        ms = MS.masses_by_mode(D, e, L, tick=S)
        print(f'   {label}: ' + '  '.join(f'{m.m:.4f}(k={m.k_left})' for m in ms if m.m > 1e-9),
              '| m^2/9:', sorted({round(m.m ** 2 / 9, 5) for m in ms if m.m > 1e-9}))
    except ValueError as err:
        print(f'   {label}: {err}; singular values {np.round(np.linalg.svd(MS.block(D, e, L), compute_uv=False), 4)}')
print('   before (plain tick, c = 1): m^2/9 = 2, 15 + 4 phi =', round(15 + 4 * PHI, 5), ', 19 - 4 phi =', round(19 - 4 * PHI, 5))
for nm, sel in (('up', (lambda p: p.name == 'u', lambda p: p.name == 'Q' and p.charge == 2 / 3)),
                ('down', (lambda p: p.name == 'd', lambda p: p.name == 'Q' and abs(p.charge + 1 / 3) < 1e-9))):
    D = MS.day(F.corner_matrix_with(c), tick=S)
    print(f'   {nm}: {np.round(np.linalg.svd(MS.block(D, MS.select(sel[0]), MS.select(sel[1])), compute_uv=False), 4)}')

print('B. the nexus with the lifted tick: corners c_h M_h, aims on the ring carrier')
corners = {h: (c[h] * F.corner_matrix([h], True)).astype(float) for h in H}
W6 = np.linalg.matrix_power(S, 6)
def read(aim):
    U, s, _ = np.linalg.svd(MS.block(lens.observed_day(corners, S, lens.aimed(aim, (5,))), e, L))
    return s, [place[int(np.argmax(abs(U[:, i])))] for i in range(5)], [float(max(abs(U[:, i]) ** 2)) for i in range(5)]
tally = {}
for h0 in H:
    s, at, sharp = read(h0)
    p0 = P.particle(h0)
    tally.setdefault(p0.name, []).append((set(at[3:]) == set(p0.places), at[0] in p0.places, sharp, s))
for k, v in tally.items():
    print(f'   aim {k}: two lightest on the aimed places {sum(a for a, *_ in v)}/{len(v)}; heaviest on an aimed place '
          f'{sum(b for _, b, *_ in v)}/{len(v)}; mean sharpness {np.round(np.mean([x[2] for x in v], axis=0), 2)}')
print('   prediction 4: aims one ring step apart (S^6)')
for h0 in H[:5]:
    h1 = ROOTS[int(np.flatnonzero(W6[:, INDEX[h0]])[0])]
    print(f'      {P.particle(h0).name} {P.particle(h0).places} -> {P.particle(h1).places}: max |dm| = {np.max(abs(read(h0)[0] - read(h1)[0])):.2e}')
