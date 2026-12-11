"""Run 1802: E8's bracket for the electron family. Exact. Run from the repo root:
  .venv/bin/python sims/run1802/run.py
PUT IN: E8 node order, labels (colour = nodes 1,3; weak = node 2; hypercharge reading A; Q = T3 + Y), the names of the
sixteen (tower/sixteen.py), copies (coefficients on nodes 6,7,8), carriers between copies (run 1778)."""
import sys, json, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from tower import e8, sixteen, charges

R = e8.ROOTS; RS = set(R); P = e8.pair; add = e8.add; neg = e8.neg
OUT = {}
def say(*a): print(*a); sys.stdout.flush()
def fs(x): return str(F(x))

# ---- vectors of the Cartan as coefficient tuples; pair(v, w) = v.C.w ; solve C w = g for a form g ----
C = [[F(x) for x in row] for row in e8.CARTAN]
def solve(g):
    n = 8; A = [row[:] + [F(g[i])] for i, row in enumerate(C)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))
def ip(u, v): return P(u, v)
def lin(*terms):  # sum c*v
    out = (F(0),) * 8
    for c, v in terms: out = tuple(a + F(c) * b for a, b in zip(out, v))
    return out

n1, n2, n3 = e8.node(0), e8.node(1), e8.node(2)
Qv = solve(charges.FORMS['electric'][1])
Yv = solve(charges.FORMS['hyper_A'][1])
T3v = tuple(F(x, 2) for x in n2)
# checks: the vectors reproduce the tower's labels on all 240 roots
assert all(ip(v, Qv) == charges.electric(v) and ip(v, Yv) == charges.hyper_A(v) and ip(v, T3v) == charges.weak(v) for v in R)
assert Qv == lin((1, T3v), (1, Yv))
say("Q = T3 + Y as vectors: exact.")
G = {'Q': ip(Qv, Qv), 'T3': ip(T3v, T3v), 'Y': ip(Yv, Yv), 'T3.Y': ip(T3v, Yv), 'Y.n1': ip(Yv, n1), 'Y.n2': ip(Yv, n2), 'Y.n3': ip(Yv, n3),
     'T3.n1': ip(T3v, n1), 'T3.n3': ip(T3v, n3), 'Q.n1': ip(Qv, n1), 'Q.n3': ip(Qv, n3)}
say({k: fs(v) for k, v in G.items()})
OUT['gram'] = {k: fs(v) for k, v in G.items()}
Zv = lin((1, T3v), (-ip(T3v, Qv) / ip(Qv, Qv), Qv))
say("Z = T3 - (<T3,Q>/|Q|^2) Q ; <T3,Q>/|Q|^2 =", fs(ip(T3v, Qv) / ip(Qv, Qv)), " |Z|^2 =", fs(ip(Zv, Zv)), " <Z,Q> =", fs(ip(Zv, Qv)),
    " sin^2 (=<T3,Q>/|Q|^2) as T3^2/Q^2 =", fs(ip(T3v, T3v) / ip(Qv, Qv)))
OUT['Z'] = dict(Z=[fs(x) for x in Zv], Z2=fs(ip(Zv, Zv)), coeff=fs(ip(T3v, Qv) / ip(Qv, Qv)), T3sq_over_Qsq=fs(ip(T3v, T3v) / ip(Qv, Qv)))
# the SM's four: colour plane (n1, n3), Q, Z. All mutually orthogonal?
col_g = [[ip(a, b) for b in (n1, n3)] for a in (n1, n3)]   # [[2,-1],[-1,2]]? (n1,n3 adjacent)
det = F(col_g[0][0] * col_g[1][1] - col_g[0][1] * col_g[1][0])
inv = [[col_g[1][1] / det, -col_g[0][1] / det], [-col_g[1][0] / det, col_g[0][0] / det]]
assert all(ip(Qv, x) == 0 for x in (n1, n3)) and all(ip(Zv, x) == 0 for x in (n1, n3, Qv))
def colour_sq(v):
    a, b = ip(v, n1), ip(v, n3)
    return a * (inv[0][0] * a + inv[0][1] * b) + b * (inv[1][0] * a + inv[1][1] * b)
# room: neutral roots
neutral = [v for v in R if ip(v, n1) == 0 and ip(v, n3) == 0 and ip(v, n2) == 0 and ip(v, Yv) == 0]
say("room roots (neutral under colour, weak, Y):", len(neutral))
# rank of the room's span and orthogonality to the SM's four
def rank(vs):
    M = [[F(x) for x in v] for v in vs]; r = 0
    for c in range(8):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0: M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
rk_room = rank(neutral)
say("rank of room span:", rk_room, "; rank of SM four (n1,n3,Q,Z):", rank([n1, n3, Qv, Zv]), "; together:", rank(neutral + [n1, n3, n2, Yv]))
assert rk_room == 4 and rank(neutral + [n1, n3, n2, Yv]) == 8
OUT['room_rank'] = rk_room
# an orthogonal basis of the room's span so rest^2 can be read off directly: rest = 2 - SM part; check with room projection
room_basis = []
for v in neutral:
    if rank(room_basis + [v]) > len(room_basis): room_basis.append(v)
rg = [[ip(a, b) for b in room_basis] for a in room_basis]
# invert 4x4 gram
def inv_mat(M):
    n = len(M); A = [[F(x) for x in M[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]
rginv = inv_mat(rg)
def room_sq(v):
    a = [ip(v, b) for b in room_basis]
    return sum(a[i] * rginv[i][j] * a[j] for i in range(4) for j in range(4))

def shares(v):
    ph = F(ip(v, Qv)) ** 2 / ip(Qv, Qv)
    z = F(ip(v, Zv)) ** 2 / ip(Zv, Zv)
    c = colour_sq(v); r = room_sq(v)
    assert ph + z + c + r == ip(v, v), (v, ph, z, c, r)   # adds to 2 exactly, incl. room projection: no leftover
    return dict(photon=ph, Z=z, colour=c, room=r)
S = {v: shares(v) for v in R}
say("all 240: photon + Z + colour + room = 2 exactly (room = projection on the span of the 20 neutral roots): OK")

# ---- names ----
COPYLAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
def trip(v): return (v[5], v[6], v[7])
def copy_of(v):
    for k, l in COPYLAB.items():
        if trip(v) == l: return k
    for k, l in COPYLAB.items():
        if trip(v) == tuple(-x for x in l): return -k
    return None
copies = {k: [v for v in R if copy_of(v) == k] for k in COPYLAB}
carrier = {}
for i in COPYLAB:
    for j in COPYLAB:
        if i != j:
            cand = [c for c in R if all(add(v, c) in set(copies[j]) for v in copies[i])]
            assert len(cand) == 1; carrier[(i, j)] = cand[0]
name1 = {v: sixteen.name_of(sixteen.plus_set(v)) for v in copies[1]}
def shift(v, i): return v if i == 1 else add(v, carrier[(1, i)])
NAME = {}   # root -> (kind, copy, name)
for v in copies[1]:
    for i in COPYLAB:
        NAME[shift(v, i)] = (name1[v], i)
        NAME[neg(shift(v, i))] = ('bar ' + name1[v], -i)
def labels(v):
    c = (ip(v, n1), ip(v, n3)); return dict(colour=c, twoT3=ip(v, n2), Y=fs(charges.hyper_A(v)), Q=fs(charges.electric(v)))
def describe(v):
    v = tuple(v); lab = labels(v); n = NAME.get(v)
    if n: kind = "%s in %scopy %d" % (n[0], "mirror " if n[1] < 0 else "", abs(n[1]))
    else:
        col, t2, Y = lab['colour'], lab['twoT3'], F(lab['Y'])
        if col == (0, 0) and t2 == 0 and Y == 0: kind = "room root (neutral)"
        elif col != (0, 0) and t2 == 0 and Y == 0: kind = "colour gauge root"
        elif col == (0, 0) and abs(t2) == 2 and Y == 0: kind = "W root"
        elif col == (0, 0) and abs(t2) == 1 and abs(Y) == F(1, 2): kind = "Higgs-shaped (colourless weak doublet, |Y|=1/2)"
        elif col != (0, 0) and abs(t2) == 1 and abs(Y) == F(5, 6): kind = "leptoquark-type gauge (3,2)_{5/6}"
        else: kind = "other outside copies"
    return dict(kind=kind, **lab, storey=e8.top(v), copy_triple=list(trip(v)))
e1 = [v for v in copies[1] if name1[v] == 'e']; ec = [v for v in copies[1] if name1[v] == 'e^c']
nu = [v for v in copies[1] if name1[v] == 'nu']; nuc = [v for v in copies[1] if name1[v] == 'nu^c']
assert len(e1) == len(ec) == len(nu) == len(nuc) == 1
eL, eC, nuL, nuC = e1[0], ec[0], nu[0], nuc[0]
say("copy-1 roots: e_L", eL, "e^c", eC, "nu_L", nuL, "nu^c", nuC)
say("mass pi(e_L) == e^c:", sixteen.mass_pair(eL) == eC, " pi(nu)==nu^c:", sixteen.mass_pair(nuL) == nuC)
OUT['roots'] = dict(e_L=eL, e_c=eC, nu_L=nuL, nu_c=nuC)
# the other copies' namesakes
OUT['namesakes'] = {f"copy{i}": dict(e_L=shift(eL, i), e_c=shift(eC, i), nu_L=shift(nuL, i), nu_c=shift(nuC, i)) for i in COPYLAB}
say("carriers (copy 1 -> i):", {i: carrier[(1, i)] for i in (2, 3, 4)})

# ---- 1. decomposition of H_alpha ----
say("\n== 1. H_alpha = alpha (coroot = root, |alpha|^2 = 2): squared components (add to 2) ==")
def srow(v):
    s = S[v]; return {k: fs(x) for k, x in s.items()}
members = [('e_L', eL), ('e^c', eC), ('nu_L', nuL), ('nu^c', nuC)]
for v in copies[1]:
    if name1[v] in ('d', 'u') and (ip(v, n1), ip(v, n3)) == (1, 0): members.append((name1[v] + ' (colour (1,0))', v))
for nm, v in members:
    say("  %-20s Q=%-5s 2T3=%-2d Y=%-5s  photon %s  Z %s  colour %s  room %s" % (nm, charges.electric(v), ip(v, n2), charges.hyper_A(v), *[fs(S[v][k]) for k in ('photon', 'Z', 'colour', 'room')]))
OUT['decomp'] = {nm: dict(roots=v, Q=fs(charges.electric(v)), **srow(v)) for nm, v in members}
# every root in a copy: same shares as its copy-1 namesake? and the whole census
cen = Counter()
for v in R:
    s = S[v]; cen[(fs(charges.electric(v)), fs(s['photon']), fs(s['Z']), fs(s['colour']), fs(s['room']))] += 1
say("census over 240 roots: (Q, photon, Z, colour, room) -> count")
for k, c in sorted(cen.items()): say("   ", k, c)
OUT['census'] = [dict(Q=k[0], photon=k[1], Z=k[2], colour=k[3], room=k[4], count=c) for k, c in sorted(cen.items())]
# photon component proportional to Q (identity) : component along Qv/|Q| is Q(alpha)/|Q|
ok = all(S[v]['photon'] == F(charges.electric(v)) ** 2 / ip(Qv, Qv) for v in R)
say("photon component^2 = Q(alpha)^2/|Q|^2 for all 240:", ok, "; |Q|^2 =", fs(ip(Qv, Qv)))
for q in (F(1), F(2, 3), F(1, 3), F(4, 3)):
    say("   share of 2 at charge", q, ":", fs(q * q / ip(Qv, Qv) / 2))
OUT['photon_share'] = {fs(q): fs(q * q / ip(Qv, Qv) / 2) for q in (F(1), F(2, 3), F(1, 3), F(4, 3))}
OUT['Q2'] = fs(ip(Qv, Qv))
# are the shares the same for all roots with equal (Q, T3, colour-type)? i.e. in all four copies
for nm, v in members[:4]:
    for i in (2, 3, 4):
        w = shift(v, i)
        say("   %s copy %d: shares %s" % (nm, i, [fs(S[w][k]) for k in ('photon', 'Z', 'colour', 'room')]))
# does the room share vary by copy? the room projection
OUT['copy_shares'] = {nm: {str(i): {k: fs(S[shift(v, i)][k]) for k in ('photon', 'Z', 'colour', 'room')} for i in COPYLAB} for nm, v in members[:4]}

# ---- 2. meetings ----
say("\n== 2. meetings among {e_L, e^c, -e_L, -e^c} in the four copies (and mirror copies) ==")
S16 = []
for i in COPYLAB:
    for nm, base in (('e_L', eL), ('e^c', eC)):
        v = shift(base, i); S16.append((f"{nm}[{i}]", v)); S16.append((f"-{nm}[{i}]", neg(v)))
tab = []
for (a, u), (b, w) in itertools.combinations_with_replacement(S16, 2):
    p = ip(u, w); s = add(u, w); isroot = s in RS; zero = all(x == 0 for x in s)
    row = dict(a=a, b=b, ip=p, sum_is_root=isroot, sum_zero=zero, norm2=ip(s, s))
    if isroot: row['sum'] = describe(s); row['sum_root'] = s
    tab.append(row)
OUT['meetings'] = tab
roots_rows = [r for r in tab if r['sum_is_root']]
say("pairs", len(tab), "sums that are roots", len(roots_rows), "zero sums", sum(r['sum_zero'] for r in tab))
for r in tab:
    if r['a'].lstrip('-').endswith('[1]') and r['b'].lstrip('-').endswith('[1]') :
        say("  within copy 1: %-8s + %-8s ip=%2d norm2=%2s root=%s %s" % (r['a'], r['b'], r['ip'], r['norm2'], r['sum_is_root'], r.get('sum', {}).get('kind', '') if r['sum_is_root'] else ('(zero)' if r['sum_zero'] else '')))
say("  --- all root sums, grouped by kind of sum ---")
bykind = defaultdict(list)
for r in roots_rows: bykind[r['sum']['kind']].append("%s+%s" % (r['a'], r['b']))
for k, l in bykind.items(): say("  ", k, len(l), l[:8])
OUT['sum_kinds'] = {k: len(l) for k, l in bykind.items()}
say("  --- full list of sums that are roots ---")
for r in roots_rows: say("   %-9s + %-9s ip=%2d -> %s Q=%s 2T3=%s Y=%s col=%s storey %d" % (r['a'], r['b'], r['ip'], r['sum']['kind'], r['sum']['Q'], r['sum']['twoT3'], r['sum']['Y'], r['sum']['colour'], r['sum']['storey']))
say("  --- inner products between particle and anti in each pair of copies (e_L[i] vs e_L[j], e_L[i] vs e^c[j]) ---")
for nm1, b1, nm2, b2 in (('e_L', eL, 'e_L', eL), ('e_L', eL, 'e^c', eC)):
    say("  ", nm1, nm2, [[ip(shift(b1, i), shift(b2, j)) for j in (1, 2, 3, 4)] for i in (1, 2, 3, 4)])
# squared meeting amplitude shares of e_L + (-e_L)
v = eL; s = add(v, neg(v)); say("  e_L + (-e_L) =", s, "(zero): bracket [E_a, E_-a] = H_a, shares:", srow(v))

# ---- 3. emission ----
say("\n== 3. emission: [H, E_alpha] = alpha(H) E_alpha; H = Q/|Q| (unit photon direction) ==")
Qn = ip(Qv, Qv)
for nm, v in members[:4]:
    say("   %-5s alpha(H_unit) = Q/|Q| = %s / sqrt(%s)  (squared %s)" % (nm, charges.electric(v), fs(Qn), fs(F(charges.electric(v)) ** 2 / Qn)))
OUT['emission'] = {nm: dict(Q=fs(charges.electric(v)), coupling_sq=fs(F(charges.electric(v)) ** 2 / Qn)) for nm, v in members[:4]}
# run 1791: q = <alpha, w_Q>; the w_Q there is (-1/3,-1/3,-1/3,1,0) on the slots with square 4/3: compare
say("   run 1791 w_Q square on the slots: 3/9 + 1 =", fs(F(3, 9) + 1), "; here |Q|^2 =", fs(Qn), " -> same vector, and q = <alpha, w_Q> = Q(alpha); unit H differs by |Q| = sqrt(4/3)")
# all roots: Q-values consistent with 1791's charge list
cq = Counter(abs(charges.electric(v)) for v in R); say("   |Q| census (240 roots):", {fs(k): c for k, c in sorted(cq.items())})
OUT['Qcensus'] = {fs(k): c for k, c in sorted(cq.items())}

# ---- 4. weak vertices ----
say("\n== 4. W roots (+- node 2) acting on the sixteen (copy 1 and namesakes) ==")
Wr = [n2, neg(n2)]; OUT['W_roots'] = Wr; say("  W roots:", Wr, " pair with Q, Y:", [(ip(w, Qv), ip(w, Yv)) for w in Wr])
wrows = {}
for i in COPYLAB:
    for v in copies[1]:
        u = shift(v, i)
        for sgn, w in (('+', n2), ('-', neg(n2))):
            s = add(u, w)
            if s in RS:
                tgt = NAME[s]; wrows.setdefault((i, name1[v], str(labels(v)['colour']), sgn), tgt)
for i in (1,):
    for (ii, nm, col, sgn), tgt in sorted(wrows.items()):
        if ii == i: say("  copy %d: %-4s colour %s + (%sn2) -> %s in copy %d" % (i, nm, col, sgn, tgt[0], tgt[1]))
allw = {(k[1], k[2], k[3], v) for k, v in wrows.items()}
# check same in all copies
same = all(wrows.get((i, nm, col, sgn)) is not None and wrows[(i, nm, col, sgn)] == (wrows[(1, nm, col, sgn)][0], i) for (ii, nm, col, sgn) in list(wrows) if ii == 1 for i in COPYLAB)
say("  same action in all four copies (target = same-name partner in same copy):", same)
OUT['W_action'] = {f"copy{k[0]} {k[1]} col{k[2]} {k[3]}n2": [v[0], v[1]] for k, v in wrows.items() if k[0] == 1}
inert = [name1[v] + str(labels(v)['colour']) for v in copies[1] if add(v, n2) not in RS and add(v, neg(n2)) not in RS]
say("  inert under both W roots (copy 1):", sorted(set(inert)))
OUT['W_inert'] = sorted(set(inert))
e_to_nu = add(eL, n2) == nuL; say("  e_L + n2 == nu_L :", e_to_nu, "; nu_L - n2 == e_L:", add(nuL, neg(n2)) == eL, "; e_L - n2 root?", add(eL, neg(n2)) in RS)
# e^c under all gauge-type roots of the forces: which roots r have e^c + r a root and that is in the same copy
gauge_hits = []
for v in R:
    s = add(eC, v)
    if s in RS and NAME.get(s, (None, 0))[1] == 1 and v not in copies[1]: gauge_hits.append((v, NAME[s][0], describe(v)['kind']))
say("  e^c + (root outside copy 1) staying in copy 1:", Counter((n, k) for _, n, k in gauge_hits))
OUT['ec_gauge'] = {f"{n} / {k}": c for (n, k), c in Counter((n, k) for _, n, k in gauge_hits).items()}
gauge_hits_e = []
for v in R:
    s = add(eL, v)
    if s in RS and NAME.get(s, (None, 0))[1] == 1 and v not in copies[1]: gauge_hits_e.append((v, NAME[s][0], describe(v)['kind']))
say("  e_L + (root outside copy 1) staying in copy 1:", Counter((n, k) for _, n, k in gauge_hits_e))
OUT['eL_gauge'] = {f"{n} / {k}": c for (n, k), c in Counter((n, k) for _, n, k in gauge_hits_e).items()}
# 240 roots: kind distribution of roots r with e_L + r a root, any
say("  all roots r with e_L + r a root:", Counter(describe(v)['kind'] if not NAME.get(v) else ('in copy/mirror' ) for v in R if add(eL, v) in RS))
say("  e_L + (-nu_L) =", add(eL, neg(nuL)), "= -n2:", add(eL, neg(nuL)) == neg(n2))
say("  labels of every root r with e_L + r a root (outside the four sixteens' roots), grouped:")
grp = Counter()
for v in R:
    if add(eL, v) in RS and not NAME.get(v):
        d = describe(v); grp[(d['kind'], str(d['colour']), d['twoT3'], d['Y'], d['Q'], d['storey'], NAME[add(eL, v)][0] if add(eL, v) in NAME else '-')] += 1
for k, c in sorted(grp.items(), key=str): say("    ", k, c)
OUT['eL_partners_outside'] = {str(k): c for k, c in grp.items()}
json.dump(OUT, open('sims/run1802/results.json', 'w'), indent=1, default=lambda o: str(o))
