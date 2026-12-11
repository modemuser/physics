"""Exhaustive census of a net of NOR/NAND gates on one global tick (numpy). Every start 2^n.
Gates: ins[i] = list of input nodes; kind[i] in 'NOR','NAND'. Node i is bit i of the state."""
import numpy as np
from math import gcd

def ring(n, off):
    return [[off + (i - 1) % n] for i in range(n)]

def step_table(ins, kind):
    n = len(ins)
    s = np.arange(1 << n, dtype=np.uint32)
    f = np.zeros(1 << n, dtype=np.uint32)
    for i in range(n):
        if kind[i] == 'NOR':
            acc = np.zeros(1 << n, dtype=np.uint32)
            for j in ins[i]:
                acc |= (s >> np.uint32(j)) & np.uint32(1)
            bit = np.uint32(1) - acc
        else:
            acc = np.ones(1 << n, dtype=np.uint32)
            for j in ins[i]:
                acc &= (s >> np.uint32(j)) & np.uint32(1)
            bit = np.uint32(1) - acc
        f |= bit << np.uint32(i)
    return f

def census(ins, kind=None, k_squarings=12):
    """returns dict with I (cycle states sorted), fI (f on I as index into I), label (cycle id per I
    state, = min index in cycle), basin size per cycle label, period per label."""
    n = len(ins)
    if kind is None:
        kind = ['NOR'] * n
    f = step_table(ins, kind)
    g = f.copy()
    for _ in range(k_squarings):
        g = g[g]
    mark = np.zeros(1 << n, dtype=bool)
    mark[g] = True
    I = np.flatnonzero(mark).astype(np.uint32)
    m = len(I)
    pos = np.full(1 << n, -1, dtype=np.int64)
    pos[I] = np.arange(m)
    fI = pos[f[I]]
    assert (fI >= 0).all(), "image not closed"
    assert len(np.unique(fI)) == m, "f not injective on the cycle set (transient longer than 2^k)"
    lab = np.arange(m, dtype=np.int64)
    p = fI.copy()
    for _ in range(16):
        lab = np.minimum(lab, lab[p])
        p = p[p]
    assert (lab[fI] == lab).all()
    labs, inv, counts = np.unique(lab, return_inverse=True, return_counts=True)  # counts = period
    basin = np.bincount(lab[pos[g]], minlength=m)
    return dict(n=n, I=I, fI=fI, lab=lab, labs=labs, inv=inv, period=counts,
                basin=basin[labs], f=f, pos=pos)

def bits(I, j):
    return ((I >> np.uint32(j)) & np.uint32(1)).astype(np.int64)

def frame_period(C, mask_nodes, dmax=None):
    """smallest d >= 1 with frame(f^d s) = frame(s) for all s of the cycle, per cycle (array over labs).
    frame = the bits at mask_nodes."""
    I, fI, inv, per = C['I'], C['fI'], C['inv'], C['period']
    code = np.zeros(len(I), dtype=np.int64)
    for k, j in enumerate(mask_nodes):
        code |= bits(I, j) << k
    ncyc = len(per)
    result = np.zeros(ncyc, dtype=np.int64)
    todo = np.ones(ncyc, dtype=bool)
    cur = np.arange(len(I))
    dm = int(per.max()) if dmax is None else dmax
    for d in range(1, dm + 1):
        cur = fI[cur]
        bad = np.bincount(inv[code[cur] != code], minlength=ncyc)
        ok = (bad == 0) & todo
        result[ok] = d
        todo &= ~ok
        if not todo.any():
            break
    return result

def cycle_states(C, label_index):
    """ordered list of states (as ints) of the cycle with index label_index (index into labs)"""
    I, fI, inv, labs = C['I'], C['fI'], C['inv'], C['labs']
    start = labs[label_index]
    out = [int(I[start])]
    s = fI[start]
    while s != start:
        out.append(int(I[s])); s = fI[s]
    return out
