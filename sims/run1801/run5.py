"""Run 1801 part 5: frames and Fano planes of the 240 structures with identity r0; compare E16 counts."""
import sys, pickle, json, io, contextlib
sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import run as P1
from run import *
import numpy as np
from collections import Counter, defaultdict
D = pickle.load(open('<local-path>', 'rb'))
r0 = D['r0']; TABS = [t.astype(np.int64) for t in D['tables']]
def say(*a): print(*a, flush=True)
imag = [i for i in range(N) if G[i, r0] == 0]
repsI = [i for i in imag if i < int(NEG[i])]
frames = set()
def grow(cur, cand):
    if len(cur) == 7: frames.add(tuple(sorted(cur))); return
    for k in cand: grow(cur + [k], [x for x in cand if x > k and G[k, x] == 0])
grow([], repsI)
say("frames through r0:", len(frames))
pm = lambda a: min(a, int(NEG[a]))
fano_of = defaultdict(set); tabs_of = Counter(); stab_of_T = Counter()
for ti, T in enumerate(TABS):
    for fr in frames:
        ok = True; lines = set()
        for a in range(7):
            for b in range(a + 1, 7):
                c = int(T[fr[a], fr[b]])
                if pm(c) not in fr: ok = False; break
                lines.add(frozenset((a, b, fr.index(pm(c)))))
            if not ok: break
        if ok:
            tabs_of[fr] += 1; fano_of[fr].add(frozenset(lines)); stab_of_T[ti] += 1
say("frames closed by at least one structure:", len(tabs_of), "; structures per frame:", Counter(tabs_of.values()), "; distinct Fano planes per frame:", Counter(len(v) for v in fano_of.values()))
say("frames per structure:", Counter(stab_of_T.values()))
# frames that contain no root of V? count frames through r0 in V etc. (r0 in V as reference identity is node 1 root, not in V) skip
json.dump(dict(frames_through_root=len(frames), structs_per_frame=dict(Counter(tabs_of.values())), planes_per_frame=dict(Counter(len(v) for v in fano_of.values())),
               frames_per_structure=dict(Counter(stab_of_T.values()))), open('<local-path>', 'w'))
