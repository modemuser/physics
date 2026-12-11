"""Run 1266: the tower's links given a fair chance. Stage 2 of the tower's clocks (after run 1265).

Machine: plain NOR gates, all firing together each tick; rings are the tower's (RING_WIRING W1: each
gate NOT of the one before). The kind of link is the variable under test. Every count is over ALL
starts unless a restriction is named in the output. No random numbers.
Usage: .venv/bin/python sims/run1266/run.py [A|B|C|all]
"""
import json, os, sys, time
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, HERE)
from sims.params import var, variables_used
from physics.engine import Net, analyse, group_val, cycles_by_length

FLOOR_RING = var('FLOOR_RING'); ROOF_RING = var('ROOF_RING')
FLOOR_CLOCK = var('FLOOR_CLOCK'); ROOF_CLOCK = var('ROOF_CLOCK'); DAY = var('DAY')
RING_WIRING = var('RING_WIRING'); LINK_ENTRY = var('LINK_ENTRY'); VALVE_NAND = var('VALVE_NAND')
HUB_RING = var('HUB_RING'); GEN_RING = var('GEN_RING')
RETURN_KEPT = var('RETURN_LENGTHS_KEPT'); BRIDGE_DAY = var('BRIDGE_LENGTHS_DAY')
ONE_WAY = var('ONE_WAY_BRIDGES'); TOUCH = var('TOUCH_DISTANCES'); NU_ONE_WAY = var('NEUTRINO_ONE_WAY')
assert RING_WIRING == 'W1'

MAXBITS = 22          # exhaustive up to 2^22 starts; above that the restriction is named
OUT = {}

def clock(n): return n if n % 2 == 0 else 2 * n

# ------------------------------------------------------------------ link kinds (Part A)
ENTRY_KINDS = {
    'erase': ('nor',   'target gate <- NOR(pred, link); rest link 0, active link 1 writes 0; 1 NOR; one tick'),
    'nand':  ('nand',  'target gate <- NAND(pred, link); rest link 1, active link 0 writes 1; 4 NORs read within the tick '
                       '(clocked: NOT NOR(NOT pred, NOT link), which in a ring of NOT gates is an erase entry one gate earlier fed NOT link, '
                       'one extra NOR and one extra tick on the link)'),
    'or':    ('ornot', 'target gate <- OR(NOT pred, link); rest link 0, active link 1 writes 1; 2 NORs (NOR then NOT); '
                       'clocked, NOT pred is the ring gate before, so this IS an erase entry at that gate followed by a plain ring gate'),
    'xor':   ('xnor',  'target gate <- NOT(pred XOR link) = (NOT pred) XOR link; rest link 0, active link 1 flips; 4 NORs read within the tick; '
                       'no layered NOR circuit computes it from inputs of one age (each layer of NORs flips monotone/antimonotone), so clocked it mixes ticks'),
}

def build_A(kind, up, down, k_up=0, k_down=0, a=None, b=None, tap_up=None, tap_down=None, valve_entry='nor'):
    """Floor ring a, roof ring b. kind in ENTRY_KINDS or 'valve_nand'/'valve_nor' (NandLoop's valve and latch:
    l0 = valve(l1, src), l1 = NOT l0, target gate 0 <- valve_entry(pred, l1))."""
    a = a or FLOOR_RING; b = b or ROOF_RING
    net = Net(); F = net.ring(a, 'f'); R = net.ring(b, 'r')
    tap_up = a - 1 if tap_up is None else tap_up
    tap_down = b - 1 if tap_down is None else tap_down
    extra = {}
    def link(src, tgt_ring, k, tag):
        s = net.chain(src, k, f'c{tag}')
        if kind in ENTRY_KINDS:
            net.set(tgt_ring[0], ENTRY_KINDS[kind][0], [tgt_ring[-1], s])
        else:
            vop = 'nandv' if kind == 'valve_nand' else 'norv'
            l0 = net.add(f'l0{tag}'); l1 = net.add(f'l1{tag}')
            net.set(l0, vop, [l1, s]); net.set(l1, 'not', [l0])
            net.set(tgt_ring[0], valve_entry, [tgt_ring[-1], l1])
            extra[tag] = [l0, l1]
    if up: link(F[tap_up], R, k_up, 'u')
    if down: link(R[tap_down], F, k_down, 'd')
    return net, F, R, extra

def free_shift(x, K, N):
    """Free ring of N NOT gates: (T^K x)_i = x_{i-K} xor (K odd). x is the ring's value as bits 0..N-1."""
    out = np.zeros_like(x)
    for i in range(N):
        out |= ((x >> ((i - K) % N)) & 1) << i
    if K % 2: out ^= (1 << N) - 1
    return out

def free_period(x, N):
    for q in range(1, 2 * N + 1):
        if True:
            pass
    res = np.zeros_like(x)
    undecided = np.ones(len(x), bool)
    for q in range(1, 2 * N + 1):
        ok = (free_shift(x, q, N) == x) & undecided
        res[ok] = q; undecided &= ~ok
    return res

def target_fate(r, tgt, N):
    """For each start: 'untouched' (target on its own free orbit at its own free phase), 'phase moved'
    (on its own free orbit, running freely, at another phase), 'overwritten' (anything else)."""
    x0 = group_val(r['start'], tgt); xK = group_val(r['att'], tgt); K = r['K']
    fp = free_period(x0, N)
    proj = r['proj']['T']
    fate = np.full(len(x0), 2)
    for rr in range(2 * N):
        hit = (free_shift(x0, K + rr, N) == xK) & (proj == fp)
        moved = hit & (rr % np.maximum(fp, 1) != 0)
        fate[hit & ~moved & (fate == 2)] = 0
        fate[moved & (fate == 2)] = 1
    return Counter({0: 'untouched', 1: 'phase moved, pattern kept', 2: 'overwritten'}[int(v)] for v in fate)

def slaved(r, src, tgt):
    """At the attractor: how many distinct target states go with one source state (1 = target is a
    function of the source alone)."""
    s = group_val(r['att'], src); t = group_val(r['att'], tgt)
    pairs = np.unique(np.stack([s, t], 1), axis=0)
    c = Counter(pairs[:, 0].tolist())
    return dict(max_targets_per_source_state=max(c.values()), source_states=len(c), pairs=len(pairs))

def run_A_case(kind, up, down, k, a=None, b=None, valve_entry='nor'):
    a = a or FLOOR_RING; b = b or ROOF_RING
    net, F, R, ex = build_A(kind, up, down, k if up else 0, k if down else 0, a, b, valve_entry=valve_entry)
    groups = {'F': F, 'R': R}
    n = net.n
    restricted = None
    if n <= MAXBITS:
        r = analyse(net, groups if not (up ^ down) else dict(groups, T=(R if up else F)), maxP=1 << 16)
    else:
        # restriction: chain gates start at 0; rings and latches over all their states
        free_bits = F + R + sum(ex.values(), [])
        N = 1 << len(free_bits)
        idx = np.arange(N, dtype=np.int64)
        starts = np.zeros(N, np.int64)
        for j, bit in enumerate(free_bits): starts |= ((idx >> j) & 1) << bit
        restricted = f'chain gates start at 0 ({N} starts of the rings and latches)'
        r = analyse(net, groups if not (up ^ down) else dict(groups, T=(R if up else F)), starts=starts, T=4096)
    fpj, rpj, P = r['proj']['F'], r['proj']['R'], r['P']
    nst = len(P)
    cF, cR = clock(a), clock(b)
    day = int(((P == np.lcm(cF, cR)) & (fpj == cF) & (rpj == cR)).sum())
    out = dict(kind=kind, up=up, down=down, k=k, bits=n, nor_count=net.nor_count(), starts=nst, restricted=restricted,
               day=day, day_share=round(day / nst, 4),
               floor_clock_kept=int((fpj == cF).sum()), roof_clock_kept=int((rpj == cR).sum()),
               only_floor=int(((fpj == cF) & (rpj != cR)).sum()), only_roof=int(((fpj != cF) & (rpj == cR)).sum()),
               floor_frozen=int((fpj == 1).sum()), roof_frozen=int((rpj == 1).sum()),
               floor_periods=dict(sorted(Counter(fpj.tolist()).items())), roof_periods=dict(sorted(Counter(rpj.tolist()).items())),
               joint_cycles=int(r['ncycles']), cycles_by_length=cycles_by_length(r))
    if up ^ down:
        src, tgt, N = (F, R, b) if up else (R, F, a)
        out['target_fate'] = dict(target_fate(r, tgt, N))
        out['slaved'] = slaved(r, src, tgt)
    return out

def part_A():
    res = []
    # unlinked reference
    net = Net(); F = net.ring(FLOOR_RING, 'f'); R = net.ring(ROOF_RING, 'r')
    r = analyse(net, {'F': F, 'R': R, 'T': R})
    ref = dict(kind='none', joint_cycles=int(r['ncycles']), cycles_by_length=cycles_by_length(r),
               day=int(((r['proj']['F'] == FLOOR_CLOCK) & (r['proj']['R'] == ROOF_CLOCK)).sum()), starts=len(r['P']),
               slaved=slaved(r, F, R))
    kinds = list(ENTRY_KINDS) + ['valve_nand', 'valve_nor']
    for kind in kinds:
        for (up, down) in [(True, False), (False, True), (True, True)]:
            for k in range(0, 9):
                if kind == 'xor' and up and down and k > 2:
                    res.append(dict(kind=kind, up=up, down=down, k=k, not_run='a bijection with long cycles; k > 2 not run'))
                    continue
                t0 = time.time()
                o = run_A_case(kind, up, down, k)
                o['secs'] = round(time.time() - t0, 1)
                res.append(o)
                print('A', kind, 'up' if up else '', 'down' if down else '', k, o['day'], '/', o['starts'],
                      'F', o['floor_clock_kept'], 'R', o['roof_clock_kept'], 'frz', o['floor_frozen'], o['roof_frozen'],
                      'cyc', o['joint_cycles'], o.get('target_fate', ''), o.get('slaved', ''), o['restricted'] or '', flush=True)
    # valve with NAND entries (dual check) for one-way down and both, k = 0
    for vk in ['valve_nand', 'valve_nor']:
        for (up, down) in [(True, False), (False, True), (True, True)]:
            o = run_A_case(vk, up, down, 0, valve_entry='nand'); o['valve_entry'] = 'nand'; res.append(o)
            print('A dual', vk, up, down, o['day'], o['floor_clock_kept'], o['roof_clock_kept'], o.get('target_fate', ''))
    OUT['A'] = dict(reference_unlinked=ref, cases=res,
                    entry_kinds={k: v[1] for k, v in ENTRY_KINDS.items()},
                    valve='l0 = valve(l1, src) (NAND or NOR as one gate), l1 = NOT l0, target gate 0 <- NOR(pred, l1) (NandLoop); '
                          'valve_entry nand: target gate 0 <- NAND(pred, l1)')

# ------------------------------------------------------------------ Part B: the closed loop of BOT-066
def build_B(a=3, b=5, valve='nandv', entry='nor', full=True, read=None, write=0, roof_reads=None):
    net = Net(); A = net.ring(a, 'a'); Bq = net.ring(b, 'b'); l0 = net.add('l0'); l1 = net.add('l1')
    read = b - 1 if read is None else read
    roof_reads = a - 1 if roof_reads is None else roof_reads
    net.set(Bq[0], entry, [Bq[-1], A[roof_reads]])
    net.set(l0, valve, [l1, Bq[read]]); net.set(l1, 'not', [l0])
    if full: net.set(A[write], entry, [A[(write - 1) % a], l1])
    return net, A, Bq, [l0, l1]

def run_B_case(**kw):
    net, A, Bq, L = build_B(**kw)
    r = analyse(net, {'a': A, 'b': Bq, 'l': L})
    a = len(A); b = len(Bq)
    lat = group_val(r['att'], L)
    pin = (r['proj']['l'] == 1)
    rest = 0 if kw.get('entry', 'nor') == 'nor' else 1      # the entry's rest value of l1
    silent = pin & (((lat >> 1) & 1) == rest)
    active = pin & (((lat >> 1) & 1) != rest)
    ap, bp = r['proj']['a'], r['proj']['b']
    cls = Counter(zip(r['P'].tolist(), ap.tolist(), r['proj']['l'].tolist(), silent.tolist()))
    return dict(kw, starts=len(ap), floor_clock_kept=int((ap == clock(a)).sum()), floor_blink=int((ap == 2).sum()),
                floor_frozen=int((ap == 1).sum()), roof_periods=dict(sorted(Counter(bp.tolist()).items())),
                roof_own_clock=int((bp == clock(b)).sum()),
                latch_pinned_silent=int(silent.sum()), latch_pinned_active=int(active.sum()), latch_moving=int((~pin).sum()),
                floor_clock_with_latch_silent=int(((ap == clock(a)) & silent).sum()),
                floor_clock_with_latch_moving=int(((ap == clock(a)) & ~pin).sum()),
                classes={f'{k}': v for k, v in sorted(cls.items())})

def part_B():
    out = {}
    base = []
    for entry in ['nor', 'nand']:
        for valve in ['nandv', 'norv']:
            for full in [True, False]:
                o = run_B_case(valve=valve, entry=entry, full=full); base.append(o)
                print('B', entry, valve, full, o['classes'])
    out['tower_wiring_and_duals'] = base
    # the tower's check: must be 600 / 412 / 12
    t = [o for o in base if o['entry'] == 'nor' and o['valve'] == 'nandv' and o['full']][0]
    out['reproduces_BOT066'] = (t['classes'] == {'(2, 2, 1, True)': 412, '(2, 2, 2, False)': 12, '(6, 6, 1, True)': 600})
    assert out['reproduces_BOT066']
    var_gate = []
    for (a, b) in [(3, 5), (3, 8)]:
        for valve in ['nandv', 'norv']:
            for read in range(b):
                for write in range(a):
                    for rr in range(a):
                        o = run_B_case(a=a, b=b, valve=valve, read=read, write=write, roof_reads=rr)
                        var_gate.append({k: o[k] for k in ['a', 'b', 'valve', 'read', 'write', 'roof_reads', 'starts', 'floor_clock_kept',
                                                           'floor_frozen', 'latch_pinned_silent', 'latch_pinned_active', 'latch_moving',
                                                           'floor_clock_with_latch_silent', 'floor_clock_with_latch_moving'] if k in o}
                                        | dict(a=a, b=b, valve=valve, read=read, write=write, roof_reads=rr))
        print('B gates done', a, b, flush=True)
    out['which_gates'] = var_gate
    sizes = []
    for a in [3, 5]:
        for b in [4, 5, 6, 8, 10]:
            for valve in ['nandv', 'norv']:
                o = run_B_case(a=a, b=b, valve=valve); o.pop('classes')
                sizes.append(o)
                print('B size', a, b, valve, o['floor_clock_kept'], '/', o['starts'], 'frozen', o['floor_frozen'], flush=True)
    out['sizes'] = sizes
    OUT['B'] = out

# ------------------------------------------------------------------ Part C: the hub, return wires, bridges
def johnson_loop(L, src_ring=3, kind='erase', tap=0):
    """A loop of L NOT gates closed through ONE entry gate fed by a gate of a ring of src_ring (the
    generation clock). Every start of the loop and of the clock."""
    net = Net(); G = net.ring(src_ring, 'g'); Lp = net.ring(L, 'h')
    if kind in ENTRY_KINDS:
        net.set(Lp[0], ENTRY_KINDS[kind][0], [Lp[-1], G[tap]])
    else:
        vop = 'nandv' if kind == 'valve_nand' else 'norv'
        l0 = net.add('l0'); l1 = net.add('l1')
        net.set(l0, vop, [l1, G[tap]]); net.set(l1, 'not', [l0]); net.set(Lp[0], 'nor', [Lp[-1], l1])
    return net, G, Lp

def part_C_loops():
    rows = []
    for src in [3, 5, 7]:
        for kind in ['erase', 'nand', 'or', 'xor', 'valve_nand']:
            for L in range(1, 23 if src > 3 else 19):
                net, G, Lp = johnson_loop(L, src, kind)
                if net.n <= MAXBITS:
                    r = analyse(net, {'G': G, 'L': Lp})
                    restricted = None
                else:
                    # restriction: the clock on its main cycle at every phase (the single-one start and its shifts) is
                    # all starts of the clock ring that tick; the loop over all its starts
                    continue
                gp, lp = r['proj']['G'], r['proj']['L']
                ok = gp == clock(src)            # starts in which the generation clock ticks
                n_ok = int(ok.sum())
                rows.append(dict(src_ring=src, kind=kind, L=L, starts_with_clock=n_ok,
                                 loop_frozen=int(((lp == 1) & ok).sum()), loop_ticking=int(((lp > 1) & ok).sum()),
                                 loop_periods=dict(sorted(Counter(lp[ok].tolist()).items()))))
            print('C loop', src, kind, [(x['L'], x['loop_frozen'], x['starts_with_clock']) for x in rows if x['src_ring'] == src and x['kind'] == kind], flush=True)
    return rows

def build_hub(g, e, ret=None, k=0, variant='replace', gen=None, hub=None, ret_from=None, entry_kind='erase'):
    """Generation clock (ring GEN_RING), tapped at gate g, enters hub ring (HUB_RING) at gate e.
    ret: None (no return), 'hub' (return into the hub's own entry, taken ret_from gates downstream,
    default 1, through k NOT gates), 'gen' (return from hub gate e+1 through k NOT gates into gen gate 0).
    variant for 'hub': 'replace' (the entry gate reads return and clock, not its ring predecessor),
    'nor3' (the entry reads predecessor, clock and return: a three-input NOR in the combinational reading),
    'merged' (clocked: clock and return OR-ed first by two NORs, then the spare input of the entry)."""
    gen = gen or GEN_RING; hub = hub or HUB_RING
    net = Net(); G = net.ring(gen, 'g'); H = net.ring(hub, 'h')
    eop = ENTRY_KINDS[entry_kind][0]
    net.set(H[e], eop, [H[(e - 1) % hub], G[g]])
    loop = None
    if ret == 'hub':
        rf = 1 if ret_from is None else ret_from
        s = net.chain(H[(e + rf) % hub], k, 'c')
        if variant == 'replace':
            net.set(H[e], eop, [s, G[g]]); loop = rf + 1 + k
        elif variant == 'nor3':
            net.set(H[e], 'nor3', [H[(e - 1) % hub], G[g], s]); loop = rf + 1 + k
        elif variant == 'merged':
            n1 = net.add('m1', 'nor', [G[g], s]); n2 = net.add('m2', 'not', [n1])
            net.set(H[e], 'nor', [H[(e - 1) % hub], n2]); loop = rf + 1 + k + 2
    elif ret == 'gen':
        s = net.chain(H[(e + 1) % hub], k, 'c')
        net.set(G[0], 'nor', [G[-1], s]); loop = None
    return net, G, H, loop

def hub_signature(net, G, H, starts):
    """Attractors from the given starts; each as the hub's sequence over one joint cycle, read from the tick
    at which the generation clock shows its first state on the cycle (100...)."""
    r = analyse(net, {'G': G, 'H': H}, starts=starts, T=2048)
    adv = r['adv']
    sigs = set(); frozen = 0; ticking = 0; gen_ok = 0
    gref = 1  # gen state with only gate 0 on
    for s, P, hp, gp in zip(r['att'], r['P'], r['proj']['H'], r['proj']['G']):
        if gp == clock(len(G)): gen_ok += 1
        if hp == 1: frozen += 1
        else: ticking += 1
        x = np.array([s]); seq = []
        for t in range(int(P)):
            seq.append((int(group_val(x, G)[0]), int(group_val(x, H)[0])))
            x = adv(x)
        # rotate to the first tick where the clock is at gref (if it ever is)
        idx = [i for i, (gv, hv) in enumerate(seq) if gv == gref]
        i0 = idx[0] if idx else min(range(len(seq)), key=lambda i: seq[i])
        sigs.add(tuple(hv for gv, hv in seq[i0:] + seq[:i0]))
    return sigs, frozen, ticking, gen_ok, len(r['P'])

def hub_starts(net, G, H):
    """Restriction (named): the generation clock at its single-one state 100..; hub over all its states;
    chain and merge gates at 0."""
    hub = len(H); N = 1 << hub
    idx = np.arange(N, dtype=np.int64)
    st = np.full(N, 1 << G[0], np.int64)
    for j, bit in enumerate(H): st |= ((idx >> j) & 1) << bit
    return st

def part_C_hub():
    out = {}
    for entries_name, entries in [('e in 0,1,2', [0, 1, 2]), ('e in 0,2,4', [0, 2, 4])]:
        for start_kind in ['all hub starts', 'hub starts 0']:
            sig = {}
            for g in range(GEN_RING):
                for e in entries:
                    net, G, H, _ = build_hub(g, e)
                    st = hub_starts(net, G, H)
                    if start_kind == 'hub starts 0': st = st[:1]
                    sig[(g, e)] = hub_signature(net, G, H, st)[0]
            keys = list(sig)
            shared = sum(1 for i in range(len(keys)) for j in range(i + 1, len(keys)) if sig[keys[i]] & sig[keys[j]])
            distinct = len({frozenset(v) for v in sig.values()})
            out[f'nine_boxes {entries_name}, {start_kind}'] = dict(pairs_sharing_an_attractor=shared, distinct_boxes=distinct,
                                                                     attractors_per_box=[len(sig[k]) for k in keys])
            print('C nine', entries_name, start_kind, shared, distinct, flush=True)
    # hub ring sizes and generation ring sizes (the HUB_RING tweak)
    sizes = []
    for gen in [3, 5]:
        for hub in [3, 4, 5, 6, 7, 8, 9]:
            sig = {}
            for g in range(3):
                for e in [0, 1, 2]:
                    net, G, H, _ = build_hub(g % gen, e, gen=gen, hub=hub)
                    st = hub_starts(net, G, H)
                    sig[(g, e)] = hub_signature(net, G, H, st)[0]
            keys = list(sig)
            shared = sum(1 for i in range(len(keys)) for j in range(i + 1, len(keys)) if sig[keys[i]] & sig[keys[j]])
            sizes.append(dict(gen=gen, hub=hub, pairs_sharing=shared, distinct=len({frozenset(v) for v in sig.values()})))
            print('C sizes', gen, hub, shared, sizes[-1]['distinct'], flush=True)
    out['hub_sizes'] = sizes
    # return wires into the hub's own entry
    ret = []
    for variant in ['replace', 'nor3', 'merged']:
        for entry_kind in (['erase', 'nand', 'xor'] if variant != 'nor3' else ['erase']):
            if variant == 'merged' and entry_kind != 'erase': continue
            for k in range(0, 17):
                rowL = None; fr = tk = ok = tot = 0
                for g in range(GEN_RING):
                    for e in [0, 1, 2]:
                        net, G, H, L = build_hub(g, e, ret='hub', k=k, variant=variant, entry_kind=entry_kind)
                        st = hub_starts(net, G, H)
                        _, f_, t_, o_, n_ = hub_signature(net, G, H, st)
                        fr += f_; tk += t_; ok += o_; tot += n_; rowL = L
                if rowL is None or rowL < 3 or rowL > 18: continue
                ret.append(dict(variant=variant, entry=entry_kind, L=rowL, k=k, starts=tot, hub_frozen=fr, hub_ticking=tk, gen_clock_kept=ok))
                print('C return', variant, entry_kind, rowL, fr, '/', tot, flush=True)
    out['return_into_hub'] = ret
    # return from the hub into the generation clock (run 797)
    rg = []
    for k in range(0, 17):
        fr = ok = tot = 0
        for g in range(GEN_RING):
            for e in [0, 1, 2]:
                net, G, H, _ = build_hub(g, e, ret='gen', k=k)
                st = hub_starts(net, G, H)
                _, f_, t_, o_, n_ = hub_signature(net, G, H, st)
                fr += f_; ok += o_; tot += n_
        rg.append(dict(k=k, starts=tot, hub_frozen=fr, gen_clock_kept=ok))
        print('C return gen', k, fr, ok, tot, flush=True)
    out['return_into_gen'] = rg
    OUT['C_hub'] = out

def part_C_bridge():
    """A guessed rebuild of BOT-177's colourless loop: generation clock (3) -> hub (5) at gate 0; a bridge of n
    NOT gates from hub gate 2 into roof (8) gate 0; back down from the roof's top through a latch written by a
    valve into hub gate 3's spare input (the 'loop'). Entry kinds as in A for the bridge's entry into the roof.
    Optional touch: roof's top gate on the spare input of the bridge gate at distance d from the roof.
    Starts (named restriction): clock at 100, hub, roof and latch over all states, bridge gates at 0."""
    rows = []
    for back in ['valve_nand', 'none']:
        for kind in ['erase', 'nand', 'xor', 'valve_nand']:
            for n in range(1, 9):
                for d in [None] + list(range(0, 6)):
                    if d is not None and (d >= n or kind != 'erase'): continue
                    net = Net(); G = net.ring(GEN_RING, 'g'); H = net.ring(HUB_RING, 'h'); R = net.ring(ROOF_RING, 'r')
                    net.set(H[0], 'nor', [H[-1], G[0]])
                    chain = []; cur = H[2]
                    for j in range(n):
                        cur = net.add(f'c{j}', 'not', [cur]); chain.append(cur)
                    if kind in ENTRY_KINDS: net.set(R[0], ENTRY_KINDS[kind][0], [R[-1], cur])
                    else:
                        v0 = net.add('v0'); v1 = net.add('v1'); net.set(v0, 'nandv', [v1, cur]); net.set(v1, 'not', [v0])
                        net.set(R[0], 'nor', [R[-1], v1])
                    latch = []
                    if back == 'valve_nand':
                        l0 = net.add('l0'); l1 = net.add('l1'); net.set(l0, 'nandv', [l1, R[-1]]); net.set(l1, 'not', [l0])
                        net.set(H[3], 'nor', [H[2], l1]); latch = [l0, l1]
                    if d is not None:
                        c = chain[n - 1 - d]          # distance d from the roof (d = 0: the gate that feeds the roof)
                        net.set(c, 'nor', [net.nodes[c][1][0], R[-1]])
                    free = H + R + latch + ([] if kind in ENTRY_KINDS else [v0, v1])
                    N = 1 << len(free); idx = np.arange(N, dtype=np.int64)
                    st = np.full(N, 1 << G[0], np.int64)
                    for j, bit in enumerate(free): st |= ((idx >> j) & 1) << bit
                    r = analyse(net, {'G': G, 'H': H, 'R': R, 'C': chain}, starts=st, T=2048)
                    P = r['P']; gp, hp, rp, cp = (r['proj'][x] for x in 'GHRC')
                    rows.append(dict(back=back, kind=kind, n=n, touch=d, starts=len(P),
                                     loop_day=int(((P == DAY) & (gp == FLOOR_CLOCK)).sum()),
                                     roof_8=int((rp == ROOF_CLOCK).sum()), bridge_frozen=int((cp == 1).sum()),
                                     roof_frozen=int((rp == 1).sum()), hub_frozen=int((hp == 1).sum()),
                                     periods=dict(sorted(Counter(P.tolist()).items()))))
                    print('C bridge', back, kind, n, d, rows[-1]['loop_day'], rows[-1]['roof_frozen'], rows[-1]['bridge_frozen'], '/', len(P), flush=True)
    OUT['C_bridge'] = rows

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    t0 = time.time()
    if which in ('A', 'all'): part_A()
    if which in ('B', 'all'): part_B()
    if which in ('C', 'all'):
        OUT['C_loops'] = part_C_loops(); part_C_hub(); part_C_bridge()
    OUT['variables_used'] = variables_used()
    OUT['secs'] = round(time.time() - t0, 1)
    fn = os.path.join(HERE, f'results_{which}.json' if which != 'all' else 'results.json')
    json.dump(OUT, open(fn, 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print('wrote', fn, OUT['secs'], 's')
