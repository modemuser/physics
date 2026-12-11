"""Run 1266 engine: synchronous networks of gates on bits, every start, exact attractors.

A network is a list of nodes; node i is (op, inputs). All nodes fire together each tick
(the next value of node i is op of the CURRENT values of its inputs). Ops:
  'not'  : NOT a              = NOR(a, a), one NOR
  'nor'  : NOR(a, b)          one NOR
  'nand' : NAND(a, b)         four NORs read within the tick (NandLoop goal 5's combinational reading)
  'ornot': OR(NOT a, b)       = NOT NOR(NOT a, b); NOT a is the ring gate before, so in a ring of NOT gates
                               this is an erase entry followed by a plain gate (see lab notes)
  'xnor' : NOT(a XOR b)       four NORs read within the tick (combinational reading only: no layered
                               NOR circuit computes it from inputs of one age, see lab notes)
  'nor3' : NOR(a, b, c)       three two-input NORs read within the tick (combinational reading)
  'nandv','norv': the valve gates of NandLoop (NAND, NOR) as one gate.
No random numbers. Every count is over every start unless the caller restricts the starts.
"""
import numpy as np

def _op(name, ins):
    if name == 'not':   return 1 - ins[0]
    if name == 'nor':   return 1 - (ins[0] | ins[1])
    if name in ('nand', 'nandv'): return 1 - (ins[0] & ins[1])
    if name == 'norv':  return 1 - (ins[0] | ins[1])
    if name == 'ornot': return (1 - ins[0]) | ins[1]
    if name == 'xnor':  return 1 - (ins[0] ^ ins[1])
    if name == 'nor3':  return 1 - (ins[0] | ins[1] | ins[2])
    if name == 'const0': return ins[0] & 0
    raise ValueError(name)

class Net:
    def __init__(self):
        self.nodes = []      # [op, [inputs]]
        self.names = []
    def add(self, name, op='not', ins=None):
        self.nodes.append([op, list(ins) if ins is not None else []])
        self.names.append(name)
        return len(self.nodes) - 1
    def set(self, i, op, ins):
        self.nodes[i] = [op, list(ins)]
    @property
    def n(self): return len(self.nodes)
    def ring(self, size, prefix):
        idx = [self.add(f'{prefix}{i}') for i in range(size)]
        for i in range(size):
            self.set(idx[i], 'not', [idx[(i - 1) % size]])
        return idx
    def chain(self, src, k, prefix):
        """k NOT gates from src; returns the last node (src itself when k = 0)."""
        cur = src
        for j in range(k):
            cur = self.add(f'{prefix}{j}', 'not', [cur])
        return cur
    def describe(self):
        return [f'{self.names[i]} = {op}({", ".join(self.names[j] for j in ins)})' for i, (op, ins) in enumerate(self.nodes)]
    def nor_count(self):
        c = {'not': 1, 'nor': 1, 'nand': 4, 'nandv': 4, 'norv': 1, 'ornot': 2, 'xnor': 4, 'nor3': 3, 'const0': 0}
        return sum(c[op] for op, _ in self.nodes)

    def step_fn(self):
        nodes = self.nodes
        def step(S):
            bits = {}
            out = np.zeros_like(S)
            for i, (op, ins) in enumerate(nodes):
                vals = []
                for j in ins:
                    if j not in bits: bits[j] = (S >> j) & 1
                    vals.append(bits[j])
                out |= (_op(op, vals) << i)
            return out
        return step

def analyse(net, groups, starts=None, T=None, maxP=2048):
    """Exact attractor of every start. groups: dict name -> list of node indices.
    Returns dict with per-start arrays: att (a state on the attractor after K ticks, K known),
    cid (cycle id), P (joint period), proj[g] (projected period of group g), and per-cycle tables."""
    n = net.n
    step = net.step_fn()
    dt = np.int64
    if starts is None:
        N = 1 << n
        S0 = np.arange(N, dtype=dt)
        nxt = step(S0)
        F = nxt.copy(); K = 1
        for _ in range(n + 1):
            F = F[F]; K *= 2
        att = F
        adv = lambda X: nxt[X]
    else:
        S0 = np.asarray(starts, dtype=dt)
        X = S0.copy()
        for _ in range(T): X = step(X)
        att = X; K = T; adv = step
    U, inv = np.unique(att, return_inverse=True)
    # period and minimum of each cycle state
    cur = adv(U); per = np.zeros(len(U), dt); mn = U.copy(); alive = np.ones(len(U), bool)
    seq = [U]
    for t in range(1, maxP + 1):
        mn = np.minimum(mn, cur)
        hit = alive & (cur == U)
        per[hit] = t; alive &= ~hit
        if not alive.any(): break
        seq.append(cur)
        cur = adv(cur)
    assert not alive.any(), 'period above maxP'
    Pm = int(per.max())
    # projected periods: least q with group equal at every place of the cycle
    reps, rid = np.unique(mn, return_inverse=True)
    proj = {}
    for g, idx in groups.items():
        mask = 0
        for j in idx: mask |= (1 << j)
        gU = U & mask
        pp = np.zeros(len(reps), dt)
        undecided = np.ones(len(reps), bool)
        cur = U.copy()
        for q in range(1, Pm + 1):
            cur = adv(cur)
            bad = ((cur & mask) != gU)
            nbad = np.bincount(rid, weights=bad.astype(float), minlength=len(reps))
            ok = (nbad == 0) & undecided
            pp[ok] = q; undecided &= ~ok
            if not undecided.any(): break
        proj[g] = pp[rid][inv]
    return dict(start=S0, att=att, K=K, P=per[inv], cid=rid[inv], ncycles=len(reps),
                proj=proj, reps=reps, rep_period=_rep_period(per, rid, len(reps)),
                adv=adv)

def _rep_period(per, rid, R):
    rp = np.zeros(R, dtype=np.int64); rp[rid] = per
    return rp

def cycles_by_length(res):
    """Number of distinct joint cycles by length."""
    from collections import Counter
    return dict(sorted(Counter(res['rep_period'].tolist()).items()))

def group_val(S, idx):
    v = np.zeros_like(S)
    for k, j in enumerate(idx): v |= ((S >> j) & 1) << k
    return v
