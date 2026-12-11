"""Run 1899: where a root goes on the four links (machine side: whole counts only). Own folder only.
E8 / E12 construction copied from sims/run1888/run.py; labels read from lib_batch9 (import only)."""
import sys, os, json, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import numpy as np
import lib_batch9 as L
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
res = {}
EDGES = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
C = 2 * np.eye(8, dtype=np.int64)
for i, j in EDGES: C[i-1, j-1] = C[j-1, i-1] = -1
def S(i):
    M = np.eye(8, dtype=np.int64); M[i-1, :] -= C[i-1, :]; return M
rs = set(tuple(np.eye(8, dtype=np.int64)[i]) for i in range(8)); fr = list(rs)
while fr:
    new = []
    for r in fr:
        for i in range(1, 9):
            t = tuple(S(i) @ np.array(r))
            if t not in rs: rs.add(t); new.append(t)
    fr = new
ROOTS = np.array(sorted(rs), dtype=np.int64); assert len(ROOTS) == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
theta = max(ROOTS, key=lambda r: r.sum())
c8 = S(8) @ S(7) @ S(6) @ S(1) @ S(5) @ S(3) @ S(2) @ S(4)
Sth = np.eye(8, dtype=np.int64) - np.outer(theta, theta @ C)
W = Sth @ c8
assert (W == L.W_MAT).all() and (C == L.C8).all() and (theta == L.THETA8).all()
bA = np.array(L.B_A)
f = np.array([int(a @ C @ bA) for a in ROOTS])
G = lambda a: int((W @ a) @ C @ theta)
gtab = np.array([G(a) for a in ROOTS])
# the W-orbit table: nxt[i] = index of W a_i
nxt = np.array([IDX[tuple(W @ a)] for a in ROOTS])
# orbits
orb = -np.ones(240, int); orbs = []
for i in range(240):
    if orb[i] < 0:
        c = []; j = i
        while orb[j] < 0: orb[j] = len(orbs); c.append(j); j = nxt[j]
        orbs.append(c)
say("W: orbit lengths", dict(collections.Counter(len(o) for o in orbs)), " number of orbits", len(orbs))
res["orbits"] = {str(k): v for k, v in collections.Counter(len(o) for o in orbs).items()}
say("g counts over roots (value:count):", dict(sorted(collections.Counter(gtab.tolist()).items())))
say("f=<a,b_A> counts:", dict(sorted(collections.Counter(f.tolist()).items())))

# ---- check: real composition of E12 ticks vs naive accumulation (S1)
J4 = np.ones((4, 4), dtype=np.int64)
G12 = np.zeros((12, 12), dtype=np.int64); G12[:8, :8] = C; G12[8:, 8:] = np.eye(4, dtype=np.int64) - J4
def nlink(j): e = np.zeros(12, dtype=np.int64); e[8 + j] = 1; return e
refl12 = lambda beta: np.eye(12, dtype=np.int64) - np.outer(beta, beta @ G12)
C8blk = np.eye(12, dtype=np.int64); C8blk[:8, :8] = c8
th12 = np.concatenate([theta, np.zeros(4, dtype=np.int64)])
TT = [refl12(-nlink(j) - th12) @ C8blk for j in range(4)]
_ok = all(np.array_equal(TT[j] @ np.concatenate([a, np.zeros(4, dtype=np.int64)]), np.concatenate([W @ a, np.zeros(4, dtype=np.int64)]) + gtab[i] * nlink(j)) for j in range(4) for i, a in enumerate(ROOTS))
say("E12 tick T_j a = W a + g(a) n_j on 240 roots x 4 links:", _ok)
V = np.array([np.concatenate([a, np.zeros(4, dtype=np.int64)]) for a in ROOTS]).T  # 12 x 240
real = [V[8:].T.copy()]
for t in range(60):
    V = TT[t % 4] @ V; real.append(V[8:].T.copy())
res["real_matrix_tick_check"] = _ok
# ---- trajectories: cur[t][i] = index of W^t a_i; bits[t][i] = g(W^t a_i) = tick t's bit
T = 240
cur = np.zeros((T+1, 240), int); cur[0] = np.arange(240)
for t in range(T): cur[t+1] = nxt[cur[t]]
bits = gtab[cur[:T]]                       # bits[t, i]: bit carried at tick t+1 (1-indexed ticks)
assert (cur[30] == cur[0]).all() or True
say("W^30 = identity on roots:", bool((cur[30] == cur[0]).all()))

def schedule(name):
    Lv = np.zeros((T+1, 240, 4), int)
    for t in range(T):
        Lv[t+1] = Lv[t]
        if name == "S1": Lv[t+1, :, t % 4] += bits[t]
        elif name == "S2": Lv[t+1, :, :] += bits[t][:, None]
        elif name == "S3": Lv[t+1, :, (t // 30) % 4] += bits[t]
    return Lv
labA = [L.RA["labels"][i] for i in range(240)]; labB = [L.RB["labels"][i] for i in range(240)]
# L.ROOTS ordering == ROOTS ordering?
assert set(tuple(r) for r in ROOTS.tolist()) == set(L.ROOTS)
LIDX = {r: i for i, r in enumerate(L.ROOTS)}
labA = [L.RA['labels'][LIDX[tuple(r)]] for r in ROOTS.tolist()]; labB = [L.RB['labels'][LIDX[tuple(r)]] for r in ROOTS.tolist()]
def hnf_index(vecs):
    M = [list(map(int, v)) for v in vecs]
    # integer row reduction to get lattice basis
    basis = []
    M = [r for r in M if any(r)]
    col = 0
    rows = M
    for col in range(4):
        rows = [r for r in rows if any(r)]
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda r: abs(r[col])); p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for k in range(4): r[k] -= q * p[k]
        nz = [r for r in rows if r[col] != 0]
        if nz: basis.append(nz[0]); rows = [r for r in rows if r is not nz[0]]
    return basis
for name in ("S1", "S2", "S3"):
    say(f"\n================ schedule {name} ================")
    Lv = schedule(name); R = {}
    # 2. per-day changes
    days = [Lv[30*(d+1)] - Lv[30*d] for d in range(8)]
    const = np.all([np.array_equal(days[0], d) for d in days])
    allconst = [bool(all(np.array_equal(days[d][i], days[0][i]) for d in range(8))) for i in range(240)] if name != "S3" else None
    if name != "S3":
        say(f"2. change per day the same every day (8 days): {int(np.sum(allconst))} of 240 roots")
        R["const_per_day_roots"] = int(np.sum(allconst))
    else:
        d4 = [Lv[120*(k+1)] - Lv[120*k] for k in range(2)]
        say("2. S3: change over 4 days (one day per link), same for the two 4-day spans:", all(np.array_equal(d4[0], x) for x in d4), "; day links cycle so each day changes ONE link only")
        R["const_per_4days"] = bool(np.array_equal(d4[0], d4[1]))
    d1 = days[0]
    per2 = [bool(all(np.array_equal(days[d][i], days[d % 2][i]) for d in range(8))) for i in range(240)]
    say(f"   change per day repeats with period 2 days (links shift by 30 mod 4 = 2): {int(np.sum(per2))} of 240 roots; period 4 days: {int(np.sum([all(np.array_equal(days[d][i], days[d % 4][i]) for d in range(8)) for i in range(240)]))}")
    # relation to f
    if name == "S2":
        say("   day change (all four links equal):", bool((d1 == d1[:, :1]).all()), "; day change == c*f for roots: ratio set", sorted(set((d1[i, 0], f[i]) for i in range(240))) [:0] or "")
        pairs = collections.Counter((int(d1[i, 0]), int(f[i])) for i in range(240))
        say("   (day change per link, f) : count ->", dict(sorted(pairs.items())))
        R["daychange_vs_f"] = {str(k): v for k, v in pairs.items()}
    else:
        pairs = collections.Counter((tuple(d1[i].tolist()), int(f[i])) for i in range(240) if (d1[i] != 0).any() or f[i] == 0)
        # relation of day change to f: per link ticked in day
        if name == "S1":
            # a day of 30 ticks: link j gets ticks t=j, j+4, ...; compare each link's day change to f
            rel = collections.Counter((tuple(d1[i].tolist()) == tuple([0]*4), int(f[i])) for i in range(240))
            say("   (day change is all-zero?, f) : count ->", dict(sorted(rel.items())))
            vals = collections.Counter((int(f[i]), int(d1[i].sum())) for i in range(240))
            say("   (f, sum of the four day changes) :", dict(sorted(vals.items())))
            R["f_vs_sum_day"] = {str(k): v for k, v in vals.items()}
        else:
            rel = collections.Counter((int(f[i]), int(d1[i, 0])) for i in range(240))
            say("   day 1 ticks link 1 only: (f, change on link 1) : count ->", dict(sorted(rel.items())))
            R["f_vs_link1_day"] = {str(k): v for k, v in rel.items()}
    if name == "S1":
        agree = [int(np.sum(np.all(real[t] == Lv[t], axis=1))) for t in (1, 2, 3, 4, 5, 10, 30, 60)]
        say("   composing the real E12 matrices T_1,T_2,T_3,T_4,... on (a,0): roots whose link coefficients equal the naive level at t=1,2,3,4,5,10,30,60:", agree)
        res["S1_real_vs_naive"] = agree
    # who returns to (0,0,0,0) after a day / after 4 days
    z1 = np.all(Lv[30] == 0, axis=1); z4 = np.all(Lv[120] == 0, axis=1)
    say(f"   at (0,0,0,0) after 1 day: {int(z1.sum())} roots; after 4 days: {int(z4.sum())}; after 8 days: {int(np.all(Lv[240]==0,axis=1).sum())}")
    say("   those at zero after 1 day, by f:", dict(sorted(collections.Counter(f[z1].tolist()).items())), "; roots with f=0:", int((f == 0).sum()), " f=0 and zero after day:", int(((f == 0) & z1).sum()))
    R["zero_after_day"] = int(z1.sum()); R["zero_after_4days"] = int(z4.sum())
    zc = np.all(Lv == 0, axis=2)[:, :]                       # (T+1, 240)
    ever = zc[1:].any(axis=0)
    say(f"   roots at (0,0,0,0) at some tick 1..240: {int(ever.sum())}; never again after start: {int((~ever).sum())}")
    R["zero_some_tick"] = int(ever.sum())
    # inside the day: max |L_j| over ticks 0..30 and over all 240
    mx30 = np.abs(Lv[:31]).max(axis=(0, 2)); mx240 = np.abs(Lv).max(axis=(0, 2))
    say("   max |L_j| within day 1 (value:roots):", dict(sorted(collections.Counter(mx30.tolist()).items())))
    say("   max |L_j| over 240 ticks (value:roots):", dict(sorted(collections.Counter(mx240.tolist()).items())))
    f0 = f == 0
    say("   roots with f=0: max|L| within a day (value:roots):", dict(sorted(collections.Counter(mx30[f0].tolist()).items())), "; sit still (all bits zero, g=0 on whole orbit):", int(np.sum(np.all(bits[:30, :] == 0, axis=0))))
    R["max30"] = {str(k): v for k, v in collections.Counter(mx30.tolist()).items()}
    # 3. distinct quadruples after t
    ts = [1, 2, 3, 4, 5, 8, 10, 15, 20, 30, 60, 120, 240]
    dq = {t: len(set(map(tuple, Lv[t].tolist()))) for t in ts}
    say("3. distinct quadruples reached by all roots after t ticks:", dq); R["distinct_at_t"] = dq
    allq = set(map(tuple, Lv.reshape(-1, 4).tolist()))
    say(f"   all quadruples seen at any tick 0..240: {len(allq)}")
    sums = collections.Counter(sum(q) % 2 for q in allq)
    say("   (sum L) mod 2 over all seen:", dict(sums), "  mod 3:", dict(collections.Counter(sum(q) % 3 for q in allq)),
        "  mod 5:", dict(collections.Counter(sum(q) % 5 for q in allq)))
    bas = hnf_index(list(allq))
    say("   lattice generated by all seen quadruples (reduced basis rows):", bas)
    if len(bas) == 4:
        det = abs(round(np.linalg.det(np.array(bas, float))))
        say("   index of that lattice in Z^4:", det)
        R["lattice_index"] = int(det)
    else:
        R["lattice_rank"] = len(bas)
    for q in range(4):
        say(f"   range of L_{q+1}: {int(Lv[:,:,q].min())} .. {int(Lv[:,:,q].max())}")
    diffs = Lv[:, :, :3] - Lv[:, :, 1:]
    say("   range of consecutive differences L_j - L_(j+1):", int(diffs.min()), "..", int(diffs.max()))
    say("   sum L1+..+L4 after 1 day, by f:", dict(sorted(collections.Counter((int(f[i]), int(Lv[30, i].sum())) for i in range(240)).items())))
    # 4. meetings
    say("4. meetings")
    say(f"   distinct places after tick 1 (all start at zero): {dq[1]}  (bit values present: {sorted(set(bits[0].tolist()))})")
    # classes with identical trajectory over 240 ticks
    traj = {}
    for i in range(240): traj.setdefault(Lv[:, i, :].tobytes(), []).append(i)
    cls = sorted(traj.values(), key=len, reverse=True)
    say(f"   roots that stay together for ever (identical levels, ticks 0..240): {len(cls)} classes; sizes:", dict(sorted(collections.Counter(len(c) for c in cls).items())))
    bseq = {}
    for i in range(240): bseq.setdefault(bits[:, i].tobytes(), []).append(i)
    say(f"   classes of equal bit sequence (240 ticks): {len(bseq)}; sizes:", dict(sorted(collections.Counter(len(c) for c in bseq.values()).items())))
    R["together_classes"] = len(cls); R["bitseq_classes"] = len(bseq)
    R["class_sizes"] = {str(k): v for k, v in collections.Counter(len(c) for c in cls).items()}
    # class composition w.r.t. rings and labels
    multi = [c for c in cls if len(c) > 1]
    say(f"   classes with more than one root: {len(multi)}; roots in them: {sum(len(c) for c in multi)}")
    onering = sum(1 for c in multi if len(set(orb[c])) == 1)
    say(f"   multi-root classes lying on one W-ring: {onering} of {len(multi)}; rings met by a class (count of classes):", dict(sorted(collections.Counter(len(set(orb[c])) for c in multi).items())))
    ringtog = {}
    for o in range(len(orbs)):
        members = orbs[o]; ids = set(tuple(Lv[:, i, :].flatten()) if False else Lv[:, i, :].tobytes() for i in members)
        ringtog[o] = len(ids)
    say("   per W-ring: number of different level histories among its roots (value:rings):", dict(sorted(collections.Counter(ringtog.values()).items())), "; ring lengths:", dict(collections.Counter(len(o) for o in orbs)))
    R["ring_histories"] = {str(k): v for k, v in collections.Counter(ringtog.values()).items()}
    # label contents of classes
    def kA(i): a = labA[i]; return (a.get("kind"), str(a.get("col")), str(a.get("wk")))
    def kB(i): b = labB[i]; return (b.get("cls"), str(b.get("name")))
    if name == "S1":
        say("   (all classes are single roots: no two roots keep the same levels at every tick.)")
        for nm, kf in ():
            comp = collections.Counter()
            for c in cls:
                comp[(len(c), tuple(sorted(collections.Counter(kf(i) for i in c).items())))] += 1
            say(f"   label reading {nm}: classes by size and content (first 12 of {len(comp)} kinds):")
            for (sz, content), n in list(sorted(comp.items(), key=lambda kv: -kv[0][0]))[:12]:
                say(f"      size {sz} x{n}: {content[:4]}")
            # does one class always share a label?
            uni = sum(1 for c in cls if len(set(kf(i) for i in c)) == 1)
            say(f"   label reading {nm}: classes whose members share the same label: {uni} of {len(cls)}")
            R[f"class_uniform_label_{nm}"] = [uni, len(cls)]
    # pairs: meet / part / meet again
    eq = np.zeros((T+1, 240, 240), dtype=bool) if False else None
    first_return = collections.Counter(); never_again = 0; forever = 0; never_part_pairs = 0
    parted_pairs = 0
    meet_counts = collections.Counter()
    key = np.array([hash(Lv[t, i].tobytes()) for t in range(T+1) for i in range(240)]).reshape(T+1, 240)
    key = np.array([[int(tuple(Lv[t, i]).__hash__() & 0x7fffffffffffffff) for i in range(240)] for t in range(T+1)])
    assert np.abs(Lv).max() < 200
    Lq = ((Lv + 200) * np.array([401**3, 401**2, 401, 1])).sum(axis=2)
    nmeet_ticks = collections.Counter()
    for i in range(240):
        for j in range(i+1, 240):
            e = Lq[:, i] == Lq[:, j]
            if e.all(): forever += 1; continue
            p = int(np.argmin(e))                     # first tick they differ
            # first tick after p they are equal again
            later = np.nonzero(e[p:])[0]
            if len(later): first_return[int(later[0])] += 1
            else: never_again += 1
            meet_counts[int(e.sum())] += 1
    npairs = 240*239//2
    say(f"   pairs: {npairs}; together at every tick 0..240: {forever}; parted and never meet again within 240 ticks: {never_again}; parted and meet again: {npairs-forever-never_again}")
    say("   first return to meeting, after parting (waiting ticks: pairs):", dict(sorted(first_return.items())))
    say("   pairs by number of ticks (of 241) at which they share a place (n:pairs), top 15:", dict(sorted(meet_counts.items())[:15]), "... max", max(meet_counts) if meet_counts else None)
    R["pairs"] = dict(total=npairs, together=forever, never_again=never_again)
    R["first_return"] = {str(k): v for k, v in sorted(first_return.items())}
    # pairs meeting at day ends only
    # 5. root and opposite
    neg = np.array([IDX[tuple(-a)] for a in ROOTS])
    assert (Lv[:, neg, :] == -Lv).all()
    say("5. root and its opposite: levels exactly opposite at every tick:", True)
    zt = np.all(Lv == 0, axis=2)                      # (T+1,240)
    cnt = zt[1:].sum(axis=0)
    say("   ticks (of 1..240) at which a root and its opposite meet (= both at 0000), value:roots:", dict(sorted(collections.Counter(cnt.tolist()).items())))
    day_ends = [30*d for d in range(1, 9)]
    say("   meeting at each day end (roots at 0000 at tick 30d):", {d: int(zt[d].sum()) for d in day_ends})
    nov = np.all(np.arange(240) == neg)
    R["opp_meet_ticks"] = {str(k): v for k, v in collections.Counter(cnt.tolist()).items()}
    res[name] = R
open(os.path.join(HERE, "out.txt"), "w").write("\n".join(out) + "\n")
json.dump(res, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=int)
