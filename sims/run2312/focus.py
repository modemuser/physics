"""Run 2312 (c): where the light and heavy electron states sit, aim by aim (signed and unsigned corners)."""
import numpy as np
from physics import particles as P
from physics.particles import feynman as F, masses as MS
from physics.modem import lens
perm = F.tick_perm(); H = MS.standing_higgs()
e = MS.select(lambda p: p.name == 'e'); L = MS.select(lambda p: p.name == 'L' and p.charge == -1)
place = [p.places[0] for p in e]
for signed in (True, False):
    corners = {h: F.corner_matrix([h], signed).astype(float) for h in H}
    tally = {}
    for h0 in H:
        U, s, _ = np.linalg.svd(MS.block(lens.observed_day(corners, perm, lens.aimed(h0, (5,))), e, L))
        at = [place[int(np.argmax(abs(U[:, i])))] for i in range(5)]       # heaviest first
        p0 = P.particle(h0)
        key = p0.name
        light_on_aim = set(at[3:]) == set(p0.places)
        heavy_on_aim = at[0] in p0.places
        sharp = [float(max(abs(U[:, i]) ** 2)) for i in range(5)]
        tally.setdefault(key, []).append((light_on_aim, heavy_on_aim, np.round(sharp, 2)))
    for k, v in tally.items():
        print(f'signed={signed} aim {k}: the two lightest on the aimed places {sum(a for a, _, _ in v)}/{len(v)}; '
              f'the heaviest on an aimed place {sum(b for _, b, _ in v)}/{len(v)}; '
              f'mean sharpness (heaviest .. lightest) {np.round(np.mean([s for _, _, s in v], axis=0), 2)}')
