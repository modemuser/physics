"""Run 1953, a follow-up on rule set 1a: where the kinds stop (written after the first run: the world did not reach 240)."""
import sys
sys.dont_write_bytecode = True
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from collections import Counter
from physics import e8, tick, labels
import numpy as np
R = e8.ROOTS; IDX = e8.INDEX; W = tick.tick_matrix(); TH = tuple(e8.THETA)
G = (e8.ROOT_ARRAY @ e8.CARTAN @ e8.ROOT_ARRAY.T).astype(int)
PERM = [IDX[e8.act(W, r)] for r in R]; ITH = IDX[TH]
add = lambda i, j: IDX[tuple(a + b for a, b in zip(R[i], R[j]))]
b = tick.day_vector()
out = open(os.path.join(HERE, "out_rule1.txt"), "w")
def say(s):
    print(s); out.write(s + "\n")
for name, c in (("alpha_1", (1, 0, 0, 0, 0, 0, 0, 0)), ("theta", TH), ("u2", (1, 2, 2, 3, 2, 2, 1, 1))):
    for reader in (True, False):
        P = {IDX[c], IDX[e8.neg(c)]}; hist = []; N = 2; Ns = []
        for t in range(1, 400):
            P = {PERM[i] for i in P}
            new = {add(i, j) for i in P for j in P if G[i, j] == -1}
            ev = sum(1 for i in P for j in P if i < j and G[i, j] == -1)
            if reader:
                new |= {add(i, ITH) for i in P if G[i, ITH] == -1}; ev += sum(1 for i in P if G[i, ITH] == -1)
            P |= new; hist.append(len(P)); N += ev; Ns.append(ev)
        last = max(t for t in range(len(hist)) if t == 0 or hist[t] != hist[t - 1]) + 1
        f = Counter(e8.inner(R[i], b) for i in P)
        neg = sum(1 for i in P if IDX[e8.neg(R[i])] in P)
        closed = all(add(i, j) in P for i in P for j in P if G[i, j] == -1)
        say(f"start {name}, reader {'present' if reader else 'absent'}: distinct roots stop at {hist[-1]} (last new kind at tick {last}); closed under joining: {closed}; "
            f"with their opposite also present: {neg}; kinds: {dict(sorted(Counter(labels.tick_frame_label(R[i]).kind for i in P).items()))}")
        say(f"    day sums f of those present: {dict(sorted(f.items()))}; events a tick over the last day: min {min(Ns[-30:])}, max {max(Ns[-30:])}, mean {sum(Ns[-30:]) / 30:.2f}; a day's events {sum(Ns[-30:])}")
allf = Counter(e8.inner(r, b) for r in R)
say(f"all 240 by day sum f: {dict(sorted(allf.items()))}; f(theta) = {e8.inner(TH, b)}")
