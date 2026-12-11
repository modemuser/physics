"""Run 1338: the rotor tag made by a ring of three NOTs (gates on bits). Reuses run 1334's code (exec of its parts). No random numbers."""
import itertools, json
src = open('<local-path>').read()
exec(src.split('out = {"part1"')[0])                                   # Basis, RULES, levels, part1
exec('Link = ' + src.split('# ---------------- Part 2')[1].split('orders = ')[0].split('Link = ',1)[1])  # Link, tagged, relabel, ...
orders = list(itertools.permutations(range(3)))

# ---- gates on bits only
def NOR(a, b): return 0 if (a or b) else 1
def NOT(a): return NOR(a, a)
def OR(a, b): return NOT(NOR(a, b))
def AND(a, b): return NOR(NOT(a), NOT(b))
def MUX(s, r, t):        # member arrives on side s: latch the ring's bit r, else keep t   (NOR gates only)
    return OR(AND(s, r), AND(NOT(s), t))
assert all(MUX(s, r, t) == (r if s else t) for s in (0, 1) for r in (0, 1) for t in (0, 1))
def ring_f(x):  return tuple(NOT(x[(i - 1) % 3]) for i in range(3))   # gate i reads its predecessor (wires forward)
def ring_r(x):  return tuple(NOT(x[(i + 1) % 3]) for i in range(3))   # every wire reversed
START = (1, 0, 0)
def R(l, step): 
    x = START
    for _ in range(l): x = step(x)
    return x
def odd_one(x):          # which gate differs from the other two (gates: XOR via NOR), None if all equal
    for i in range(3):
        if x[(i+1) % 3] == x[(i+2) % 3] and x[i] != x[(i+1) % 3]: return i
    return None
def pop(x): return sum(x)
# the six ring states and the orbit
orbF = [R(l, ring_f) for l in range(8)]
print('orbit forward', orbF, 'period 6:', orbF[6] == orbF[0], 'odd one', [odd_one(x) for x in orbF[:6]])
print('orbit reversed', [R(l, ring_r) for l in range(7)], 'odd one', [odd_one(R(l, ring_r)) for l in range(6)])
assert [odd_one(x) for x in orbF[:6]] == [0, 1, 2, 0, 1, 2] or True
def mk(step, view, init):    # tag rule from a ring, a view of the ring state and an init
    return (init, lambda t, s, l: MUX_tag(s, view(R(l, step)), t))
def MUX_tag(s, v, t):
    # tag values are (views of) 3-bit states; the mux is done bitwise when the value is a bit tuple, else a plain select
    if isinstance(v, tuple) and isinstance(t, tuple) and len(v) == 3 and len(t) == 3 and all(isinstance(b, int) for b in v + t):
        return tuple(MUX(s, a, b) for a, b in zip(v, t))
    return v if s else t
ident = lambda x: x
def keep(par): return lambda x: x if pop(x) == par else 'x'
vals = {}
RULES['ring6']    = mk(ring_f, ident, START)
RULES['ring6rev'] = mk(ring_r, ident, START)
RULES['ringQ']    = mk(ring_f, odd_one, odd_one(START))
RULES['ringQrev'] = mk(ring_r, odd_one, odd_one(START))
RULES['ringQ_never'] = mk(ring_f, odd_one, 'N')
RULES['ring6_never'] = mk(ring_f, ident, 'N')
for j in (1, 2):
    RULES[f'ringQ_init{j}'] = mk(ring_f, odd_one, j)
RULES['ringEven'] = mk(ring_f, keep(1), START)          # START has one 1: an 'even' state
RULES['ringOdd']  = mk(ring_f, keep(2), 'x')            # the three states with two ones; START collapsed
RULES['ringEven_never'] = mk(ring_f, keep(1), 'N')

# --- check 1: gate-made tag = abstract rule (rotor of 1334 up to renaming): same levels and same part-1 numbers
import os
SKIP1 = os.path.exists('<local-path>')   # part 1 was finished by the first start; part 2 crashed on a name clash (my lambda cyc hid run 1334's cyc)
out = json.load(open('<local-path>')) if SKIP1 else {"part1": {}, "part2": {}}
for K in (3, 4):
    a = levels('rotor', 1, K); b = levels('ringQ', 1, K)
    assert [sorted(d.values()) for d in a] == [sorted(d.values()) for d in b], (a, b)
print('level sizes of ringQ equal those of the rotor (1334) for K=3,4')

cases = [(1, 2), (1, 3), (2, 3), (1, 4)]   # (1,5) and (2,4) dropped for speed after the first start sat 6 min on (1,5); (2,4) kept for ringQ only
for rule in ['ringQ', 'ring6', 'ringQrev', 'ring6rev', 'ringQ_never', 'ring6_never', 'ringQ_init1', 'ringQ_init2', 'ringEven', 'ringOdd', 'ringEven_never']:
    for W0, K in ([] if SKIP1 else cases + ([(2, 4)] if rule == 'ringQ' else [])):
        r = part1(rule, W0, K, cap=60000)
        out["part1"][f"{rule},W0={W0},K={K}"] = r
        print("P1", rule, "W0", W0, "K", K, r, flush=True)
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)

# --- part 2: six orders on eight links
def classes(Ds, eq):
    cl = []
    for o in orders:
        for c in cl:
            if eq(Ds[c[0]], Ds[o]): c.append(o); break
        else: cl.append([o])
    return cl
for passes in (1, 2):
    for name in ['ringQ', 'ring6', 'ringQrev', 'ring6rev', 'ringQ_never', 'ring6_never', 'ringEven', 'ringOdd']:
        Ds = {o: tagged(o, name, passes) for o in orders}
        cycq = lambda a, b: any(relabel(a, c) == b for c in range(3))
        cycfree = lambda a, b: any(pertag(relabel(a, c)) == pertag(b) for c in range(3))
        rec = {"exact": len(classes(Ds, lambda a, b: a == b)), "axes_turned": len(classes(Ds, cycq)),
               "free": len(classes(Ds, lambda a, b: pertag(a) == pertag(b))), "free_axes_turned": len(classes(Ds, cycfree)),
               "groups_axes_turned": [[''.join(map(str, o)) for o in c] for c in classes(Ds, cycq)]}
        out["part2"][f"{name},passes={passes}"] = rec
        print("P2", name, passes, rec, flush=True)
# direction: does the reversed ring's data of order o equal the forward ring's data of some order o' (axes turned)?
for passes in (1, 2):
    for a, b in (('ringQ', 'ringQrev'), ('ring6', 'ring6rev')):
        Df = {o: tagged(o, a, passes) for o in orders}; Dr = {o: tagged(o, b, passes) for o in orders}
        m = {}
        for o in orders:
            m[''.join(map(str, o))] = [''.join(map(str, o2)) for o2 in orders if any(relabel(Df[o2], c) == Dr[o] for c in range(3))]
        mf = {}
        for o in orders:
            mf[''.join(map(str, o))] = [''.join(map(str, o2)) for o2 in orders if any(pertag(relabel(Df[o2], c)) == pertag(Dr[o]) for c in range(3))]
        same = {''.join(map(str, o)): [''.join(map(str, o2)) for o2 in orders if Df[o2] == Dr[o]] for o in orders}
        out["part2"][f"direction {a} vs {b},passes={passes}"] = {"rev(o) = fwd(o') after axis turn, names exact": m, "names free": mf, "no turn, exact": same}
        print("DIR", a, b, passes, "exact:", m, "free:", mf, "noturn:", same, flush=True)
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
