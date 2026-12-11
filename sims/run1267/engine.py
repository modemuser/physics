"""Engine of run 1267: synchronous gate nets on ones and zeros, every start counted. No random numbers.

A net is a list of nodes; node v has a list of inputs (the nodes whose wires point at v) and a gate kind,
'NOR' or 'NAND'. A gate with one input is NOT (both kinds). A gate with k inputs is the NOR (NAND) of all
k in one tick (put in: built from two-input NORs it needs 2k - 3 gates and as many ticks; ignored here).
A gate with no input gives NOR() = 1, NAND() = 0. All gates fire together each tick.
States are integers: bit v is node v.
"""
from fractions import Fraction
from collections import Counter


class Net:
    def __init__(self, inputs, kinds=None, names=None):
        self.n = len(inputs)
        self.inputs = [tuple(i) for i in inputs]
        self.kinds = kinds or ['NOR'] * self.n
        self.names = names or [str(v) for v in range(self.n)]
        self._table = None

    def step(self, s):
        out = 0
        for v in range(self.n):
            ins = self.inputs[v]
            if self.kinds[v] == 'NOR':
                b = 1
                for u in ins:
                    if (s >> u) & 1:
                        b = 0
                        break
            else:  # NAND
                b = 0
                for u in ins:
                    if not (s >> u) & 1:
                        b = 1
                        break
            out |= b << v
        return out

    def table(self):
        if self._table is None:
            self._table = [self.step(s) for s in range(1 << self.n)]
        return self._table


def is_kernel(net, s):
    """Ones independent along arrows and every zero has an arrow from a one (NOR's still condition)."""
    for v in range(net.n):
        on = (s >> v) & 1
        ins_on = any((s >> u) & 1 for u in net.inputs[v])
        if on and ins_on:
            return False
        if not on and not ins_on:
            return False
    return True


def analyse(net):
    """Every start: its cycle, the cycle's period, basin sizes, longest lead-in, on-shares per node."""
    T = net.table()
    N = len(T)
    cyc_id = [-1] * N
    depth = [0] * N
    cycles = []
    state = [0] * N  # 0 new, 1 on stack, 2 done
    for s0 in range(N):
        if state[s0]:
            continue
        path = []
        s = s0
        while state[s] == 0:
            state[s] = 1
            path.append(s)
            s = T[s]
        if state[s] == 1:  # new cycle found, starting at s
            i = path.index(s)
            cyc = path[i:]
            cid = len(cycles)
            cycles.append(cyc)
            for c in cyc:
                cyc_id[c] = cid
                depth[c] = 0
                state[c] = 2
            path = path[:i]
        # remaining path leads into a known state s
        for c in reversed(path):
            nxt = T[c]
            cyc_id[c] = cyc_id[nxt]
            depth[c] = depth[nxt] + 1
            state[c] = 2
    basin = Counter(cyc_id)
    out = []
    for cid, cyc in enumerate(cycles):
        # order the cycle in time
        P = len(cyc)
        shares = [Fraction(sum((c >> v) & 1 for c in cyc), P) for v in range(net.n)]
        out.append(dict(period=P, basin=basin[cid], states=cyc, shares=shares,
                        products=[p * (1 - p) for p in shares]))
    return dict(n=net.n, starts=N, cycles=out, max_leadin=max(depth), cyc_id=cyc_id)


def fr(x):
    return str(x) if isinstance(x, Fraction) else x


def summary(res, names=None, keep_states=False):
    """A JSON-ready summary: per cycle period, basin, shares and products (as fractions)."""
    N = res['starts']
    cs = []
    for c in sorted(res['cycles'], key=lambda c: (-c['basin'], c['period'])):
        d = dict(period=c['period'], basin=c['basin'], basin_share=str(Fraction(c['basin'], N)),
                 shares=[str(p) for p in c['shares']], products=sorted({str(q) for q in c['products']}))
        if keep_states or c['period'] <= 2:
            d['states'] = [format(s, '0%db' % res['n'])[::-1] for s in c['states']]
        cs.append(d)
    per = Counter()
    for c in res['cycles']:
        per[c['period']] += c['basin']
    still = [c for c in res['cycles'] if c['period'] == 1]
    return dict(starts=N, n_cycles=len(cs), n_still=len(still),
                starts_by_period={str(k): v for k, v in sorted(per.items())},
                share_period_above_2=str(Fraction(sum(v for k, v in per.items() if k > 2), N)),
                share_still=str(Fraction(sum(v for k, v in per.items() if k == 1), N)),
                max_leadin=res['max_leadin'], cycles=cs)


def thirds_anywhere(res):
    """Does any node, on any cycle, sit at a third or two thirds?"""
    return any(p in (Fraction(1, 3), Fraction(2, 3)) for c in res['cycles'] for p in c['shares'])


def share_set(res):
    return sorted({p for c in res['cycles'] for p in c['shares']})
