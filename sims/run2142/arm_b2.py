"""run2142, ARM B, second part (after looking at arm_b.py's output; no rule changed):
(1) 'links' conventions: damage by the parity class of the changed pixel; (2) the B-move collisions and a gas in a box."""
from common import *
import importlib, json
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    pass
from collections import Counter
# re-use arm_b's step without re-running it
src = open(os.path.join(HERE, 'arm_b.py')).read()
ns = {}
exec(src.split('# ---- B0:')[0], ns)                 # definitions only (pairs, step)
step, pairs = ns['step'], ns['pairs']
exec('GM = None\n' + src.split('# RULE (put in)')[1].split('r3 = np.random')[0].split('\n', 4)[4], ns)
bmove, nrm, qx = ns['bmove'], ns['nrm'], ns['qx']
RES = {}
# (1) damage by parity of the changed pixel
out = {}
for conv in ('links', 'links_rev', 'plus'):
    for par in ((0, 0), (0, 1), (1, 0), (1, 1)):
        mx = []; healed = 0
        for seed in range(20):
            L = 32
            r2 = np.random.default_rng(300 + seed)
            S = r2.integers(0, 240, size=(L, L))
            for t in range(40):
                S = step(S, t, conv)
            x0 = (16 + par[0], 16 + par[1])
            S2 = S.copy(); new = int(r2.integers(0, 239)); new += new >= S[x0]
            if PR[new, S[x0]] == -2:
                continue
            S2[x0] = new
            m = 0; ext = 0
            for t in range(40, 100 if conv != 'plus' else 60):
                S = step(S, t, conv); S2 = step(S2, t, conv)
                D = LINE[S] != LINE[S2]
                m = max(m, int(D.sum()))
                xs, ys = np.nonzero(D)
                if len(xs):
                    ext = max(ext, int(np.abs(xs - x0[0]).max()), int(np.abs(ys - x0[1]).max()))
                healed += (D.sum() == 0)
            mx.append((m, ext))
        out[f"{conv}_changed_pixel_parity_{par}"] = dict(max_differing_chronons=max(m for m, e in mx), largest_reach_in_pixels=max(e for m, e in mx),
                                                         ticks_healed=healed)
RES['damage_by_parity_of_changed_pixel'] = out
progress('B', 'B3b damage by parity', '; '.join(f"{k.replace('_changed_pixel_parity_', ' ')}: {v['max_differing_chronons']} pixels, reach {v['largest_reach_in_pixels']}" for k, v in out.items() if not k.startswith('plus')))
# (2) B-move: collisions, example; a gas in a box
r3 = np.random.default_rng(5)
sample = r3.choice(240, size=40, replace=False)
images = {}; coll = []
bases = [(0, 0, 0, 0), (0, 1, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 2, 1, 0), (0, -1, 0, 0)]
for x in bases:
    for ia in sample:
        for ib in sample:
            a = tuple(int(v) for v in R[ia]); b = tuple(int(v) for v in R[ib])
            st = tuple(sorted([(a, x), (b, (x[0] + 1,) + x[1:])]))
            s1 = tuple(sorted(bmove(list(st), 0)))
            if s1 in images and images[s1] != st:
                coll.append(dict(start_1=str(images[s1]), start_2=str(st), image=str(s1)))
            images[s1] = st
RES['B_move_collisions'] = dict(n=len(coll), examples=coll[:2],
                                reading="two different starts with one image: the step as defined is not one-to-one on states")
gas = []
r4 = np.random.default_rng(11)
pts = set()
while len(pts) < 40:
    pts.add(tuple(int(v) for v in r4.integers(0, 3, size=4)))
gas0 = [(tuple(int(v) for v in R[int(r4.integers(0, 240))]), p) for p in sorted(pts)]
g = gas0; hist = []; acted = []
for t in range(16):
    g2 = bmove(g, t % 4)
    acted.append(sum(1 for u, v in zip(g, g2) if u != v))
    g = g2
    hist.append(sum(1 for (a, x) in g if nrm(a) == 2))
norm_ok = all(nrm(a) + qx(x) == 2 + qx(x0) for (a, x), (_, x0) in zip(g, gas0))
gb = g
for t in range(15, -1, -1):
    gb = bmove(gb, t % 4)
RES['B_move_gas_40_in_a_box_of_81'] = dict(E8_parts_that_are_roots_by_tick=hist, chronons_acted_on_by_tick=acted, of=40,
                                          a_a_plus_q_x_kept_for_each_chronon=bool(norm_ok), note_on_norm="kept only while the actor b is a root: once b has left the 240 roots, a + p b is not a reflection",
                                          same_hops_in_reverse_order_return_the_start=sorted(gb) == sorted(gas0),
                                          largest_coordinate_at_end=max(abs(v) for (a, x) in g for v in x))
progress('B', 'B-move gas', f"40 chronons in a 3^4 box: roots by tick {hist}; acted on by tick {acted}; a.a + q(x) kept: {norm_ok}; "
         f"naive reverse returns the start: {sorted(gb) == sorted(gas0)}; collisions in the two-chronon test: {len(coll)}")
save('B2', RES)
P = json.load(open(os.path.join(HERE, 'progress.json'))); P['done'] = True
json.dump(P, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
