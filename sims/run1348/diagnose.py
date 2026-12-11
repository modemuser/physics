"""Run 1348, part 2 (same round, no new search): look inside the chain's stabiliser (order 16)."""
import sys, re, json
sys.argv = ["x"]
src = open("<local-path>").read()
head = src.split("# ---------------- 1. orbits under W")[0]
exec(head)
src2 = src.split("# ---------------- 1. orbits under W")[1].split("# ---------------- 2. what the chain leaves")[0]
# rebuild the chain stabiliser only (skip the big orbits)
G, order = MIR, WORDER
for n in range(7, 0, -1):
    o, G, order = stab(G, order, CHAIN[n - 1], act_set)
assert order == 16
els = {tuple(np.eye(8, dtype=np.int64).flatten()): np.eye(8, dtype=np.int64)}
todo = [np.eye(8, dtype=np.int64)]
while todo:
    x = todo.pop()
    for g in G:
        y = g.M @ x
        k = tuple(y.flatten())
        if k not in els:
            els[k] = y; todo.append(y)
assert len(els) == 16
out = []
neg1 = -np.eye(8, dtype=np.int64)
for M in els.values():
    g = Gen(M)
    d = {"is_identity": bool((M == np.eye(8, dtype=np.int64)).all()), "is_minus_one": bool((M == neg1).all()),
         "trace": int(np.trace(M)), "order": next(k for k in range(1, 5) if (np.linalg.matrix_power(M, k) == np.eye(8, dtype=np.int64)).all()),
         "theta_to": e8.ROOTS[g.pl[OBJ["f"]]] == e8.neg(e8.THETA) and "-theta" or ("theta" if g.pl[OBJ['f']] == OBJ['f'] else e8.ROOTS[g.pl[OBJ['f']]]),
         "alpha1_to": "alpha1" if g.pl[OBJ['g']] == OBJ['g'] else ("-alpha1" if e8.ROOTS[g.pl[OBJ['g']]] == e8.neg(e8.node(0)) else e8.ROOTS[g.pl[OBJ['g']]]),
         "frame_moved": act_frame(g, OBJ["c"]) != OBJ["c"],
         "sixteen_swapped_with_mirror": act_set(g, OBJ["d"]) != OBJ["d"],
         "b_moved": act_any(g, OBJ["b"]) != OBJ["b"],
         "eA_to": "same" if act_vec(g, OBJ["eA"]) == OBJ["eA"] else ("minus" if act_vec(g, OBJ["eA"]) == tuple(-a for a in OBJ["eA"]) else "other"),
         "eB_to": "same" if act_vec(g, OBJ["eB"]) == OBJ["eB"] else ("minus" if act_vec(g, OBJ["eB"]) == tuple(-a for a in OBJ["eB"]) else "other")}
    out.append(d)
for d in out:
    print(d)
# alternatives of eB and f and b under the chain's stabiliser
tB = orbit(OBJ["eB"], G, act_vec)
print("eB orbit:", [tuple(F(a, 6) for a in u) for u in tB])
print("eB: weights on the roots of the alternatives differ on", [sum(1 for v in e8.ROOTS if e8.pair(u, v) != e8.pair(OBJ['eB'], v)) for u in tB])
print("f orbit:", [e8.ROOTS[i] for i in orbit(OBJ["f"], G, act_root)])
print("c orbit size", len(orbit(OBJ["c"], G, act_frame)), "d orbit", len(orbit(OBJ["d"], G, act_set)))
WS = OBJ_WIRES = wire_sets
for M in els.values():
    g = Gen(M)
    perm = [WS.index(act_set(g, w)) if act_set(g, w) in WS else None for w in WS]
    if perm != [0, 1, 2, 3, 4]:
        print("wire permutation of an element:", perm)
# is the tower's frame aligned and which of the 3 aligned does the chain stabiliser reach
tc = orbit(OBJ["c"], G, act_frame)
print("alt frame aligned?", [wires.aligned(sorted(f)) for f in tc])
# alternatives to g: the second root
print("g orbit:", [e8.ROOTS[i] for i in orbit(OBJ["g"], G, act_root)])
# center: is every element's action on slabs preserving
json.dump(out, open("<local-path>", "w"), indent=1, default=str)

# chain plus two further fixings: order of what is left of the group (1 = everything fixed, no sign left either)
KS = ["a", "b", "c", "d", "eA", "eB", "f", "g"]
two = []
for X, Y in itertools.combinations(KS, 2):
    o, GX, ox = stab(G, 16, OBJ[X], KIND[X])
    if ox == 1:
        two.append((X, Y, 1)); continue
    o2, GXY, oxy = stab(GX, ox, OBJ[Y], KIND[Y])
    two.append((X, Y, oxy))
print("chain + X + Y, order of the stabiliser left:", two)
one = {}
for X in KS:
    o, GX, ox = stab(G, 16, OBJ[X], KIND[X]); one[X] = ox
print("chain + X, order left:", one)
json.dump({"chain_plus_one": one, "chain_plus_two": two}, open("<local-path>", "w"))
three = []
for X, Y, Z in itertools.combinations(KS, 3):
    cur, ordc = G, 16
    for K in (X, Y, Z):
        if ordc == 1: break
        o, cur, ordc = stab(cur, ordc, OBJ[K], KIND[K])
    three.append((X, Y, Z, ordc))
print("chain + three, trivial left:", [t[:3] for t in three if t[3] == 1], "min order", min(t[3] for t in three))
json.dump({"chain_plus_one": one, "chain_plus_two": two, "chain_plus_three": three}, open("<local-path>", "w"))
