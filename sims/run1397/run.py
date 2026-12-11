"""run1397: the hand and the bits. Exact. Run from the repo root:
  .venv/bin/python sims/run1397/run.py   (writes sims/run1397/results.json)
COPIED: setup_copied.py is sims/run1394/setup_copied.py unchanged (lines 1 to 316 of sims/run1393/run.py).
Retyped from sims/run1394/run.py: lin, half_lin, chain_wires, the nine wires, grp_name, kind, nice.
PUT IN: the nine mirrors, the stack, the atlas's names and numbering. UNDER TEST: four yes-or-no's
(which half first, the forward sign, the matter sign, the base). No mass, no measurements, no gates."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '.')
from setup_copied import *          # noqa
from setup_copied import F, Counter, defaultdict, itertools

OUT = {}
FIVE = [0, 7, 5, 2, 3]              # 0 is the closing node
FOUR = [8, 6, 4, 1]
T0 = (1, 0, 0, 3, 0, 2, 0, 1)


def nm(j): return 'closing' if j == 0 else ('hub' if j == 4 else 'node %d' % j)


def lin(j, v): return e8.mirror_node(j - 1, v) if j >= 1 else e8.mirror_root(TH, v)


def half_lin(nodes, v):
    for j in nodes: v = lin(j, v)
    return v


def grp_name(x):
    g = ROW[x]['g']
    if g == 'carriers': return "colour's six" if ROW[x]['name'].startswith('colour') else 'the weak pair'
    return GN.get(g, g)


def kind(r):
    return where(r) if ROW[r]['g'] == 'matter' else grp_name(r)


def nice(r):
    if r in CARRNAME: return CARRNAME[r]
    if ROW[r]['g'] == 'matter': return short(r)
    extra = ' Q=%s' % ROW[r]['Q'] if ROW[r]['g'] in ('weakpair', 'coltrip') else ''
    return grp_name(r) + extra + ' #%d' % IDX[r]


def cls3(r):
    if ROW[r]['g'] != 'matter': return 'other'
    return 'mirror' if copynum(r)[1] else 'member'


# ---------------------------------------------------------------- the halves as maps of stack roots (root, frame)
FLm = {r: tuple(half_lin(FIVE, r)) for r in R}
GLm = {r: tuple(half_lin(FOUR, r)) for r in R}
THp = {r: P(r, TH) for r in R}
NEG = {r: neg(r) for r in R}
MEMB = [mat[(k, m, c)] for k in range(1, 5) for (m, c) in members]      # 64 members, by copy then name
MEMBSET = set(MEMB); MIRSET = {NEG[r] for r in MEMB}


def Fs(x, b=1): return (FLm[x[0]], x[1] + b * THp[x[0]])
def Gs(x, b=1): return (GLm[x[0]], x[1])
def Mmap(x): return (NEG[x[0]], -x[1])
def Nmap(x): return (NEG[x[0]], x[1])
def Jmap(x): return (x[0], -x[1])


def smirror(beta, k, x):
    c = P(x[0], beta)
    return (tuple(a - c * bb for a, bb in zip(x[0], beta)), x[1] - c * k)


def nine_mirror(j, x, b=1):
    return smirror(e8.node(j - 1), 0, x) if j >= 1 else smirror(neg(TH), b, x)


def hist(x, first='F', b=1, K=60):
    h = [x]
    for k in range(1, K + 1):
        useF = (k % 2 == 1) == (first == 'F')
        x = Fs(x, b) if useF else Gs(x, b)
        h.append(x)
    return h


TEST = [(r, n) for r in R for n in (-1, 0, 2)]
chk = {}
chk['F and G agree with the stack mirrors of tower/stack.py (base +1)'] = all(
    (lambda v: (stack.w_of(v), stack.frame_of(v)))(c_ := __import__('functools').reduce(lambda v, j: smir(j, v), FIVE, stack.of_pair(r, n))) == Fs((r, n))
    and (lambda v: (stack.w_of(v), stack.frame_of(v)))(__import__('functools').reduce(lambda v, j: smir(j, v), FOUR, stack.of_pair(r, n))) == Gs((r, n)) for (r, n) in TEST)
chk['F as five single stack mirrors, either base'] = all(
    __import__('functools').reduce(lambda v, j: nine_mirror(j, v, b), FIVE, x) == Fs(x, b) for x in TEST for b in (1, -1))
chk['T0 is the day of five first, base +1 (frames a day = pairing with T0)'] = all(hist((r, 0))[60] == (r, P(r, T0)) for r in R)
OUT['0_checks'] = chk

# ================================================================== 1. THE BITS AGAINST EACH OTHER
sec = {}
# --- 1a. the three sign maps against the halves
sec['M commutes with F (either base) and with G'] = all(Mmap(Fs(x, b)) == Fs(Mmap(x), b) and Mmap(Gs(x)) == Gs(Mmap(x)) for x in TEST for b in (1, -1))
sec['M commutes with each of the nine mirrors (either base)'] = all(Mmap(nine_mirror(j, x, b)) == nine_mirror(j, Mmap(x), b) for x in TEST for b in (1, -1) for j in range(9))
sec['J F(b) J = F(-b) and J G J = G'] = all(Jmap(Fs(Jmap(x), b)) == Fs(x, -b) and Jmap(Gs(Jmap(x))) == Gs(x) for x in TEST for b in (1, -1))
sec['N F(b) N = F(-b) and N G N = G'] = all(Nmap(Fs(Nmap(x), b)) == Fs(x, -b) and Nmap(Gs(Nmap(x))) == Gs(x) for x in TEST for b in (1, -1))
sec['N commutes with F for one base'] = all(Nmap(Fs(x, 1)) == Fs(Nmap(x), 1) for x in TEST)
sec['J commutes with F for one base'] = all(Jmap(Fs(x, 1)) == Fs(Jmap(x), 1) for x in TEST)

# --- 1b. the forward sign as run 1393 has it: the order named on points
aA = word(FIVE); aB = word(FOUR)
cpts = then(aA, aB)                       # on points: the five, then the four
d30 = apow(cpts, 30); assert d30[0] == ID
tpts = tuple(d30[1])
sec['points, five then four, thirty times: every point moves by'] = frv(tpts)
sec['run 1393 forward (frames a day = + pairing with that), five first named on points'] = frv(tpts)
fd_F = {r: hist((r, 0), 'F')[60][1] for r in R}
fd_G = {r: hist((r, 0), 'G')[60][1] for r in R}
sec['stack roots, five first: frames a day = pairing with'] = frv(solve(C, [fd_F[e8.node(j)] for j in range(8)]))
sec['stack roots, four first: frames a day = pairing with'] = frv(solve(C, [fd_G[e8.node(j)] for j in range(8)]))
sec["run 1393's forward with five first = stack roots with FOUR first, for all 240"] = all(P(r, tpts) == fd_G[r] for r in R)

# --- 1c. sixteen settings
def reported(h, m, b, s):
    """for every name X (a root of the base dictionary): the thing is (m X, 0); its history, each step reported as (the name of the root stood as, s * frame)."""
    out = {}
    for X in R:
        H = hist((X if m == 1 else NEG[X], 0), h, b)
        out[X] = tuple(((y if m == 1 else NEG[y]), s * n) for (y, n) in H)
    return out


def seat_offset(m, b, s):
    """orbit of (member of copy 1, frame 0) under the mirrors of nodes 7, 8 and the closing node; the reported frame of the namesake in copy 4."""
    res = set()
    for (mm, cc) in members:
        x0 = (mat[(1, mm, cc)] if m == 1 else NEG[mat[(1, mm, cc)]], 0)
        orb = {x0}; todo = [x0]
        while todo:
            x = todo.pop()
            for j in (7, 8, 0):
                y = nine_mirror(j, x, b)
                if y not in orb: orb.add(y); todo.append(y)
        fr4 = [s * n for (y, n) in orb if (y if m == 1 else NEG[y]) == mat[(4, mm, cc)]]
        fr123 = sorted(s * n for (y, n) in orb for k in (1, 2, 3) if (y if m == 1 else NEG[y]) == mat[(k, mm, cc)])
        res.add((len(orb), tuple(fr123), tuple(fr4)))
    return sorted(res)


SET = [(h, m, b, s) for h in ('F', 'G') for m in (1, -1) for b in (1, -1) for s in (1, -1)]
REP = {st: reported(*st) for st in SET}
sig_full = {st: hash(tuple(REP[st][X] for X in R)) for st in SET}
rows16 = []
for st in SET:
    h, m, b, s = st
    rep = REP[st]
    fday = {X: rep[X][60][1] for X in R}
    assert all(rep[X][60][0] == X for X in R)
    Tn = solve(C, [fday[e8.node(j)] for j in range(8)])
    assert all(P(X, Tn) == fday[X] for X in R)
    step1 = {k: sorted(set(rep[mat[(k, mm, cc)]][1 if h == 'F' else 2][1] for (mm, cc) in members)) for k in range(1, 5)}
    seam_named = {k: sorted(set(s * b * THp[(mat[(k, mm, cc)] if m == 1 else NEG[mat[(k, mm, cc)]])] for (mm, cc) in members)) for k in range(1, 5)}
    rows16.append({'which half first': 'five' if h == 'F' else 'four', 'matter sign': m, 'base': b, 'frame sign': s, 'sigma = m*b*s': m * b * s,
                   'day vector against the names': frv(Tn), 'day = this sign times T0': (1 if tuple(Tn) == T0 else (-1 if tuple(Tn) == neg(T0) else None)),
                   'copy sums of frames a day (copies 1..4)': [sum(fday[mat[(k, mm, cc)]] for (mm, cc) in members) for k in range(1, 5)],
                   'frame step of a member standing in copy 1..4 when the five is done': seam_named,
                   'first frame steps of the things read as copy 1..4 (the first five-half)': step1,
                   'fourth seat (orbit size, frames of namesakes in copies 1,2,3, frame in copy 4)': seat_offset(m, b, s),
                   'table class': None})
classes = defaultdict(list)
for i, st in enumerate(SET): classes[sig_full[st]].append(i)
for ci, (sg, idxs) in enumerate(sorted(classes.items(), key=lambda kv: kv[1])):
    for i in idxs: rows16[i]['table class'] = ci
sec['sixteen settings'] = rows16
sec['number of classes of full named tables (240 things, 60 half-steps)'] = len(classes)
sec['class sizes'] = sorted(len(v) for v in classes.values())
sec['a class is exactly (which half first, sigma)'] = all(len({(SET[i][0], SET[i][1] * SET[i][2] * SET[i][3]) for i in v}) == 1 for v in classes.values()) and len(classes) == 4
sec['the day vector depends only on (half first) x sigma'] = len({(('F' == r['which half first'][:1].upper() and 1 or -1) * r['sigma = m*b*s'] * r['day = this sign times T0']) for r in rows16}) == 1 if False else \
    len({((1 if r['which half first'] == 'five' else -1) * r['sigma = m*b*s'], r['day = this sign times T0']) for r in rows16}) == 2
sec['the fourth seat depends only on sigma'] = len({(r['sigma = m*b*s'], str(r['fourth seat (orbit size, frames of namesakes in copies 1,2,3, frame in copy 4)'])) for r in rows16}) == 2
sec['the step at the five by the name stood as depends only on sigma'] = len({(r['sigma = m*b*s'], str(r['frame step of a member standing in copy 1..4 when the five is done'])) for r in rows16}) == 2

# --- 1d. read backward
HF = {r: hist((r, 0), 'F') for r in R}
HG = {r: hist((r, 0), 'G') for r in R}
sec['backward from the cut = four first: history of x at k = history (five first) of F x at k+1, all 240, k 0..59'] = all(
    HG[r][k] == hist(Fs((r, 0)), 'F', 1, 61)[k + 1] for r in R for k in range(0, 60))
sec['at even k: history (four first) of x = F applied to history (five first) of F x'] = all(
    HG[r][k] == Fs(hist(Fs((r, 0)), 'F')[k]) for r in R for k in range(0, 61, 2))
sec['the same with G: history (five first) of x at even k = G applied to history (four first) of G x'] = all(
    HF[r][k] == Gs(hist(Gs((r, 0)), 'G')[k]) for r in R for k in range(0, 61, 2))
sec['F sends members to members, mirrors to mirrors (counts)'] = [sum(1 for r in MEMB if FLm[r] in MEMBSET), sum(1 for r in MIRSET if FLm[r] in MIRSET)]
sec['G sends members to: members, mirrors, other'] = [sum(1 for r in MEMB if GLm[r] in MEMBSET), sum(1 for r in MEMB if GLm[r] in MIRSET), sum(1 for r in MEMB if GLm[r] not in MEMBSET | MIRSET)]
sec['G: the members sent to mirror members'] = [nice(r) + ' -> ' + nice(GLm[r]) for r in MEMB if GLm[r] in MIRSET]

# --- 1e. N with the run turned round
def cpow(x, k, first='F', b=1):
    for i in range(k):
        x = Fs(x, b) if first == 'F' else Gs(x, b)
        x = Gs(x, b) if first == 'F' else Fs(x, b)
    return x
def cinv(x, k, b=1):       # k turns backward from the cut before F: undo G, undo F, ...
    for i in range(k):
        x = Gs(x, b); x = Fs(x, b)
    return x
goodN = [k for k in range(1, 61) if all(Nmap(cpow(Nmap(x), k)) == cinv(x, k) for x in TEST)]
goodJ = [k for k in range(1, 61) if all(Jmap(cpow(Jmap(x), k)) == cinv(x, k) for x in TEST)]
sec['k (1..60) with N c^k N = c^-k on stack roots'] = goodN
sec['k (1..60) with J c^k J = c^-k'] = goodJ
goodNh = [k for k in range(1, 121) if all(
    Nmap(hist(Nmap(x), 'F', 1, k)[k]) == hist(x, 'G', 1, k)[k] for x in TEST)]
sec['half-steps k (1..120) with N (k half-steps, five first) N = k half-steps four first'] = goodNh

# --- 1f. the chain's sixteen as renamings
GENS = {'node 1 mirror': lambda v: e8.mirror_node(0, v), 'node 2 mirror': lambda v: e8.mirror_node(1, v), 'top root mirror': lambda v: e8.mirror_root(TH, v), 'minus one': neg}
GN4 = list(GENS)
chain = []
base_f = sorted(P(r, T0) for r in MEMB)
for bits in itertools.product((0, 1), repeat=4):
    def g(v, bits=bits):
        for bt, name in zip(bits, GN4):
            if bt: v = GENS[name](v)
        return tuple(v)
    gm = {r: g(r) for r in R}
    assert set(gm.values()) == set(R)
    label = ' x '.join(n for bt, n in zip(bits, GN4) if bt) or 'identity'
    f_named = {X: P(gm[X], T0) for X in R}
    Tg = solve(C, [f_named[e8.node(j)] for j in range(8)])
    comm_keep = all((gm[Fs(x)[0]], Fs(x)[1]) == Fs((gm[x[0]], x[1])) and (gm[Gs(x)[0]], Gs(x)[1]) == Gs((gm[x[0]], x[1])) for x in TEST)
    comm_flip = all((gm[Fs(x)[0]], -Fs(x)[1]) == Fs((gm[x[0]], -x[1])) and (gm[Gs(x)[0]], -Gs(x)[1]) == Gs((gm[x[0]], -x[1])) for x in TEST)
    # seat: orbit of (g X1, 0) under mirrors 7, 8, closing; frame of g X4
    seat = set()
    for (mm, cc) in members:
        x0 = (gm[mat[(1, mm, cc)]], 0); orb = {x0}; todo = [x0]
        while todo:
            x = todo.pop()
            for j in (7, 8, 0):
                y = nine_mirror(j, x)
                if y not in orb: orb.add(y); todo.append(y)
        seat.add((tuple(sorted(n for (y, n) in orb for k in (1, 2, 3) if y == gm[mat[(k, mm, cc)]])), tuple(n for (y, n) in orb if y == gm[mat[(4, mm, cc)]])))
    e1 = mat[(1, 'e', '')]
    chain.append({'map': label,
                  'where it sends, by name: e copy 1; u first colour copy 3; nu^c copy 4': [nice(gm[e1]), nice(gm[mat[(3, 'u', members[[m_ for m_, c_ in members].index('u')][1])]]), nice(gm[mat[(4, 'nu^c', '')]])],
                  'day vector against the new names': frv(Tg), 'its square': fr(P(Tg, Tg)),
                  'frames a day of e copy 1, nu copy 1, e copy 4': [f_named[mat[(1, 'e', '')]], f_named[mat[(1, 'nu', '')]], f_named[mat[(4, 'e', '')]]],
                  'copy sums of frames a day': [sum(f_named[mat[(k, mm, cc)]] for (mm, cc) in members) for k in range(1, 5)],
                  'the 64 members frames a day are the same multiset as before': sorted(f_named[r] for r in MEMB) == base_f,
                  'how many of the 64 members keep their own frames a day': sum(1 for r in MEMB if f_named[r] == P(r, T0)),
                  'frame step at the five of the things named copy 1..4': [sorted(set(THp[gm[mat[(k, mm, cc)]]] for (mm, cc) in members)) for k in range(1, 5)],
                  'fourth seat (frames of namesakes in 1,2,3; in 4)': sorted(seat),
                  'commutes with both halves, frame kept': comm_keep, 'commutes with both halves, frame turned over': comm_flip})
sec["the chain's sixteen as renamings"] = chain
sec['how many of the 32 (sixteen, frame kept or turned over) commute with both halves'] = sum(1 for c in chain if c['commutes with both halves, frame kept']) + sum(1 for c in chain if c['commutes with both halves, frame turned over'])
sec['which'] = [c['map'] + ' (frame kept)' for c in chain if c['commutes with both halves, frame kept']] + [c['map'] + ' (frame turned over)' for c in chain if c['commutes with both halves, frame turned over']]
sec['number of different day vectors over the sixteen'] = len({str(c['day vector against the new names']) for c in chain})
# base as an origin: frames renamed by the pairing with the top root
sec['frames renamed n -> n + pairing with the top root: frames of a member in copies 1..4 (base orbit 0,0,0,+1)'] = [0 + THp[mat[(k, 'e', '')]] + (1 if k == 4 else 0) for k in range(1, 5)]
OUT['1_bits'] = sec

# ================================================================== 2. GIVEN A FRAME DIRECTION: THE SIXTEEN AGAINST ITS MIRROR
sec = {}
fd = fd_F
def tally(vals): return dict(sorted(Counter(vals).items()))
bycopy = {}
for k in range(1, 5):
    mem = copyset[k]; mir = [NEG[r] for r in mem]
    onb = {}
    for lab, S in (('members', mem), ('mirror members', mir)):
        ups = 0; downs = 0
        for r in S:
            H = HF[r]
            for i in range(1, 61):
                d = H[i][1] - H[i - 1][1]
                if d > 0: ups += d
                if d < 0: downs -= d
        onb[lab] = {'frames a day: sum': sum(fd[r] for r in S), 'moving on, at rest, moving back': [sum(1 for r in S if fd[r] > 0), sum(1 for r in S if fd[r] == 0), sum(1 for r in S if fd[r] < 0)],
                    'frames a day, sorted': sorted(fd[r] for r in S), 'step at the first five-half': tally(THp[r] for r in S),
                    'frame steps in a day: on, back (summed over the sixteen)': [ups, downs],
                    'at rest, by name': [nice(r) for r in S if fd[r] == 0]}
    bycopy['copy %d' % k] = onb
sec['by copy, five first, base +1'] = bycopy
P_on = [r for r in R if fd[r] > 0]
sec['things moving on in the stack (frames a day above nought): how many'] = len(P_on)
sec['of them: members, mirror members, other'] = [sum(1 for r in P_on if r in MEMBSET), sum(1 for r in P_on if r in MIRSET), sum(1 for r in P_on if r not in MEMBSET | MIRSET)]
sec['M after F carries the members moving on exactly onto the mirror members moving on'] = {NEG[FLm[r]] for r in P_on if r in MEMBSET} == {r for r in P_on if r in MIRSET}
sec['members moving on, by name (member type: count over the four copies and colours)'] = tally(ROW[r]['mem'] for r in P_on if r in MEMBSET)
sec['mirror members moving on, by the name they mirror'] = tally(ROW[r]['mem'] for r in P_on if r in MIRSET)
sec['members moving on: by copy'] = tally(copynum(r)[0] for r in P_on if r in MEMBSET)
sec['mirror members moving on: by copy'] = tally(copynum(r)[0] for r in P_on if r in MIRSET)
sec['sum of charge over the things moving on (times 3)'] = fr(sum(3 * charges.electric(r) for r in P_on))
# time spent as member / mirror / other over a day
occ = {'members': Counter(), 'mirror members': Counter()}
for r in MEMB:
    for i in range(60): occ['members'][cls3(HF[r][i][0])] += 1
    for i in range(60): occ['mirror members'][cls3(HF[NEG[r]][i][0])] += 1
sec['half-steps (of 60, summed over 64 things) spent standing as member / mirror / other'] = {k: dict(v) for k, v in occ.items()}
occ1 = {}
for r in MEMB:
    c_ = Counter(cls3(HF[r][i][0]) for i in range(60))
    occ1[nice(r)] = [c_['member'], c_['mirror'], c_['other']]
sec['things that stand as member and as mirror for unequal times (member, mirror, other)'] = {k: v for k, v in occ1.items() if v[0] != v[1]}
# each single mirror
tab = {}
for j in range(9):
    mv = {r: nine_mirror(j, (r, 0)) for r in R}
    tab[nm(j)] = {'half': 'five' if j in FIVE else 'four', 'members sent to: members, mirrors, other': [sum(1 for r in MEMB if mv[r][0] in MEMBSET), sum(1 for r in MEMB if mv[r][0] in MIRSET), sum(1 for r in MEMB if mv[r][0] not in MEMBSET | MIRSET)],
                  'moves a frame number': any(mv[r][1] != 0 for r in R), 'members it moves at all': sum(1 for r in MEMB if mv[r][0] != r),
                  'mirror members it moves at all': sum(1 for r in MIRSET if mv[r][0] != r)}
sec['each of the nine mirrors on the 64 members'] = tab
# the carriers
a2 = e8.node(1)
u1 = mat[(1, 'u', [c for m_, c in members if m_ == 'u'][0])]; d1 = mat[(1, 'd', [c for m_, c in members if m_ == 'd'][0])]
gam = tuple(a - b_ for a, b_ in zip(u1, d1))
cols = sorted({c for m_, c in members if m_ == 'u'})
car = {'the weak root that turns d into u (same colour, same copy) is': ('node 2 root' if gam == a2 else ('minus node 2 root' if gam == neg(a2) else 'neither')),
       'its frames a day': fd.get(gam), 'its pairing with the top root': THp.get(gam),
       'what it does to mirror members': 'adds to the mirror of u to give the mirror of d: ' + str(tuple(a + b_ for a, b_ in zip(NEG[u1], gam)) == NEG[d1])}
for ci, cj in itertools.permutations(cols, 2):
    g2 = tuple(a - b_ for a, b_ in zip(mat[(1, 'u', ci)], mat[(1, 'u', cj)]))
    car['colour root turning u(%s) into u(%s): frames a day, pairing with top root' % (cj, ci)] = [fd[g2], THp[g2]]
sec['the carriers, five first'] = car
sec['roots that pair with the top root, by kind (the seam)'] = tally(kind(r) + ' %+d' % THp[r] for r in R if THp[r] != 0)
OUT['2_sixteen_against_mirror'] = sec

# ================================================================== 3. THE WEAK PAIR AND THE HALVES
sec = {}
def Q(r): return charges.electric(r)
def T3(r): return charges.weak(r)
def s4(r): return P(r, FW[4])
def p4(r): return P(r, RV[4])
def s3(r): return P(r, FW[3])
def has(v): return 'in' if v > 0 else 'out'
for lab, S in (('members', MEMB), ('mirror members', [NEG[r] for r in MEMB])):
    rowsF = defaultdict(Counter); rowsG = defaultdict(Counter)
    joint = Counter(); joint_w = Counter()
    for r in S:
        k = copynum(r)[0]; y = FLm[r]; z = GLm[r]
        key = ('mirror of ' if lab != 'members' else '') + ROW[r]['mem']
        rowsF[key][('to ' + ('mirror of ' if copynum(y)[1] else '') + ROW[y]['mem'] + (' in copy %d' % copynum(y)[0]) + ' from copy %d' % k,
                    'weak label %s -> %s' % (fr(T3(r)), fr(T3(y))), 'charge %+d thirds' % int(3 * (Q(y) - Q(r))), 'frame %+d' % THp[r], 'slot 4 %s -> %s' % (has(s4(r)), has(s4(y))))] += 1
        rowsG[key][('to ' + (kind(z) if ROW[z]['g'] != 'matter' else ('mirror of ' if copynum(z)[1] else '') + ROW[z]['mem'] + ' in copy %d' % copynum(z)[0]) + ' from copy %d' % k,
                    'charge %+d thirds' % int(3 * (Q(z) - Q(r))), 'slot 4 %s -> %s' % (has(s4(r)), has(s4(z))))] += 1
        joint[(THp[r], int(Q(y) - Q(r)))] += 1
        joint_w[(THp[r], fr(T3(y) - T3(r)))] += 1
    sec[lab] = {'under the five': {k: {' | '.join(kk): v for kk, v in sorted(c.items())} for k, c in sorted(rowsF.items())},
                'under the four': {k: {' | '.join(kk): v for kk, v in sorted(c.items())} for k, c in sorted(rowsG.items())},
                'the five: (frame step, change of charge in units): count': {str(k): v for k, v in sorted(joint.items())},
                'the five: (frame step, change of weak label): count': {str(k): v for k, v in sorted(joint_w.items())},
                'the five: carried a frame on, kept, a frame back': [sum(1 for r in S if THp[r] == 1), sum(1 for r in S if THp[r] == 0), sum(1 for r in S if THp[r] == -1)],
                'the five: sum of frame step times change of charge': fr(sum(THp[r] * (Q(FLm[r]) - Q(r)) for r in S)),
                'the five: sum of frame step times charge before': fr(sum(THp[r] * Q(r) for r in S)),
                'the five: sum of frame step times weak label before': fr(sum(THp[r] * T3(r) for r in S)),
                'touched by node 2 mirror (weak label not nought), by copy': [sum(1 for r in S if copynum(r)[0] == k and P(r, a2) != 0) for k in range(1, 5)],
                'touched by node 5 mirror, by copy': [sum(1 for r in S if copynum(r)[0] == k and P(r, e8.node(4)) != 0) for k in range(1, 5)],
                'touched by both node 2 and node 5': sum(1 for r in S if P(r, a2) != 0 and P(r, e8.node(4)) != 0),
                'touched by the closing mirror and by node 2: frame on, frame back': [sum(1 for r in S if THp[r] == 1 and P(r, a2) != 0), sum(1 for r in S if THp[r] == -1 and P(r, a2) != 0)],
                'touched by the closing mirror and by node 5: frame on, frame back': [sum(1 for r in S if THp[r] == 1 and P(r, e8.node(4)) != 0), sum(1 for r in S if THp[r] == -1 and P(r, e8.node(4)) != 0)]}
sec['the four keeps the slot 4 label of all 240 roots'] = all(s4(GLm[r]) == s4(r) for r in R)
sec['the four keeps the place 4 label of all 240 roots'] = all(p4(GLm[r]) == p4(r) for r in R)
sec['the five turns the slot 4 label (in or out) over on every member and every mirror member'] = all(has(s4(FLm[r])) != has(s4(r)) for r in MEMB + [NEG[x] for x in MEMB])
sec['the five: change of the slot 4 label over all 240 (label is k/5): count'] = {str(k): v for k, v in sorted(Counter(fr(s4(FLm[r]) - s4(r)) for r in R).items(), key=lambda kv: str(kv[0]))}
sec['the four: change of the slot 3 (charged weak slot) label over all 240: count'] = {str(k): v for k, v in sorted(Counter(fr(s3(GLm[r]) - s3(r)) for r in R).items(), key=lambda kv: str(kv[0]))}
sec['the five on the weak root, on node 5 root'] = [nice(FLm[a2]) + (' (turned over)' if FLm[a2] == neg(a2) else ''), nice(FLm[e8.node(4)]) + (' (turned over)' if FLm[e8.node(4)] == neg(e8.node(4)) else '')]
sec['the four on the weak root, on node 5 root'] = [nice(GLm[a2]) + ' Q=%s' % fr(Q(GLm[a2])), nice(GLm[e8.node(4)]) + ' Q=%s' % fr(Q(GLm[e8.node(4)]))]
sec['frames a day (five first): weak root, node 5 root, node 7 root, closing root (minus top)'] = [fd[a2], fd[e8.node(4)], fd[e8.node(6)], fd[neg(TH)]]
FQ = tuple(half_lin(FIVE, D3Q)); GQ = tuple(half_lin(FOUR, D3Q))
sec['the charge direction (times 3) on the forces five and the room five'] = [frv(read_forces(D3Q)), frv(read_room(D3Q))]
sec['the five sends the charge direction to (forces five, room five)'] = [frv(read_forces(FQ)), frv(read_room(FQ))]
sec['the four sends the charge direction to (forces five, room five)'] = [frv(read_forces(GQ)), frv(read_room(GQ))]
sec['pairing of the charge direction with its image under the five, the four (its square is 12)'] = [fr(P(D3Q, FQ)), fr(P(D3Q, GQ))]
# over all 240: joint of frame step and node 2 pairing, node 3 pairing, node 1 pairing
sec['all 240 under the five: (frame step, pairing with weak root): count'] = {str(k): v for k, v in sorted(Counter((THp[r], P(r, a2)) for r in R).items())}
sec['all 240: (frame step, pairing with node 3 root, colour): count'] = {str(k): v for k, v in sorted(Counter((THp[r], P(r, e8.node(2))) for r in R).items())}
OUT['3_weak_pair_and_halves'] = sec

# ================================================================== 4. THE THIRDS
sec = {}
def chain_wires(rs):
    n = len(rs)
    w0 = tuple(sum(F(n - i, n + 1) * rs[i][k] for i in range(n)) for k in range(8))
    ws = [w0]
    for i in range(n): ws.append(tuple(a - b_ for a, b_ in zip(ws[-1], rs[i])))
    return ws
NEGTH = e8.neg(TH)
NINE = chain_wires([e8.node(0), e8.node(2), e8.node(3), e8.node(4), e8.node(5), e8.node(6), e8.node(7), NEGTH])
NINEN = ['colour 0', 'colour 1', 'colour 2', 'charged weak slot', 'place 0', 'copy 1', 'copy 2', 'copy 3', 'copy 4']
def wire_cycle(nodes):
    out = {}
    for i, w in enumerate(NINE):
        x = w
        for j in nodes: x = lin(j, x)
        hit = [k for k, y in enumerate(NINE) if tuple(y) == tuple(x)]
        out[i] = hit[0] if hit else None
    moved = {i: k for i, k in out.items() if k != i}
    return moved
joins = []
for (a, b_) in EDGES9:
    fj, gj = (a, b_) if a in FIVE else (b_, a)
    assert fj in FIVE and gj in FOUR
    def rot(x, b=1, fj=fj, gj=gj): return nine_mirror(gj, nine_mirror(fj, x, b), b)
    def rotinv(x, b=1, fj=fj, gj=gj): return nine_mirror(fj, nine_mirror(gj, x, b), b)
    ord3 = all(rot(rot(rot(x, b), b), b) == x for x in TEST for b in (1, -1))
    notid = any(rot(x) != x for x in TEST)
    inv_ok = all(rotinv(rot(x, b), b) == x for x in TEST for b in (1, -1))
    lin_same = all(rot((r, 0), 1)[0] == rot((r, 0), -1)[0] for r in R)
    m_even = all(rot(Mmap(x), b) == Mmap(rot(x, b)) for x in TEST for b in (1, -1))
    moved = wire_cycle([fj, gj])
    cyc = None
    if len(moved) == 3 and None not in moved.values():
        i0 = min(moved); cyc = [i0, moved[i0], moved[moved[i0]]]
    mroots = [r for r in R if rot((r, 0))[0] != r]
    ex = None
    # an example by name: a member that it cycles, with frames
    for r in MEMB:
        y = rot((r, 0)); z = rot(y)
        if y[0] != r and y[0] in MEMBSET and z[0] in MEMBSET:
            ex = '%s -> %s [frame %+d] -> %s [frame %+d] -> back' % (nice(r), nice(y[0]), y[1], nice(z[0]), z[1]); break
    exm = None
    if ex:
        y = rot((NEG[r], 0)); z = rot(y)
        exm = '%s -> %s [frame %+d] -> %s [frame %+d] -> back' % (nice(NEG[r]), nice(y[0]), y[1], nice(z[0]), z[1])
    joins.append({'join': JNAME[(a, b_)], "the five's mirror": nm(fj), "the four's mirror": nm(gj), 'five then four has order three in the stack, either base, no frame left over': ord3 and notid,
                  'four then five is its inverse': inv_ok, 'the E8 part does not depend on the base': lin_same, 'commutes with M (the same for a thing and its opposite, frames opposite)': m_even,
                  'roots it moves': len(mroots),
                  'on the nine wires: the wire at the first place goes to the second, the second to the third': [NINEN[i] for i in cyc] if cyc else 'not a cycle of three wires of the line',
                  'direction along the line (the first wire goes to the next one up: +1; to the one two up: -1)': ((1 if cyc[1] == cyc[0] + 1 else -1) if cyc else None),
                  'a member followed (five first)': ex, 'its mirror followed': exm})
sec['the eight joins: the five mirror then the four mirror'] = joins
# the copies' rotor by name, the two cuts
def copy_cycle(nodes):
    out = {}
    for k in range(1, 5):
        r = mat[(k, 'e', '')]; x = (r, 0)
        for j in nodes: x = nine_mirror(j, x)
        out[k] = (copynum(x[0])[0] if x[0] in MEMBSET else None, x[1], ROW[x[0]]['mem'])
    return out
sec['copies under node 7 then node 8 (as five first has them)'] = {str(k): v for k, v in copy_cycle([7, 8]).items()}
sec['copies under node 8 then node 7 (as four first has them)'] = {str(k): v for k, v in copy_cycle([8, 7]).items()}
sec['copies under closing then node 8'] = {str(k): v for k, v in copy_cycle([0, 8]).items()}
sec['copies under node 8 then closing'] = {str(k): v for k, v in copy_cycle([8, 0]).items()}
# the plane at rest, c^10
L1 = {r: GLm[FLm[r]] for r in R}       # five then four, E8 parts
def Lk(r, k):
    for _ in range(k): r = L1[r]
    return r
rest = [r for r in R if fd[r] == 0]
tri = [r for r in rest if Lk(r, 3) == r and L1[r] != r]
sec['at rest and on a ring of three under five then four: how many'] = len(tri)
seen = set(); cyc3 = []
for r in tri:
    if r in seen: continue
    c3 = [r, L1[r], Lk(r, 2)]; seen.update(c3)
    frames = [hist((r, 0))[2 * i][1] for i in range(4)]
    cyc3.append({'cycle, five first': [nice(x) for x in c3], 'they add to nought': tuple(sum(v) for v in zip(*c3)) == ZERO, 'frames at turns 0, 1, 2, 3': frames,
                 'cycle, four first (the inverse turn)': [nice(x) for x in [r, FLm[GLm[r]], FLm[GLm[FLm[GLm[r]]]]]]})
sec['the plane at rest: the cycles of three'] = cyc3
L10 = {r: Lk(r, 10) for r in R}
sec['ten turns on E8 parts: order three'] = all(L10[L10[L10[r]]] == r for r in R) and any(L10[r] != r for r in R)
sec['ten turns: roots kept'] = sum(1 for r in R if L10[r] == r)
sec['ten turns: roots kept, by frames a day'] = tally(fd[r] for r in R if L10[r] == r)
sec['ten turns on the plane at rest = one turn'] = all(L10[r] == L1[r] for r in tri)
sec['ten turns in the stack: frame moved, by frames a day of the thing (five first)'] = {str(k): v for k, v in sorted(Counter((fd[r], hist((r, 0))[20][1]) for r in R).items())}
sec['ten turns: members sent to members, mirrors, other'] = [sum(1 for r in MEMB if L10[r] in MEMBSET), sum(1 for r in MEMB if L10[r] in MIRSET), sum(1 for r in MEMB if L10[r] not in MEMBSET | MIRSET)]
# rotor times advance, over the four classes of tables
scr = []
for h in ('F', 'G'):
    for sg in (1, -1):
        cc = copy_cycle([7, 8] if h == 'F' else [8, 7])
        rotor = 1 if cc[1][0] == 2 else -1            # copy 1 goes to copy 2: +1 ; to copy 3: -1
        e1 = mat[(1, 'e', '')]
        f = REP[(h, sg, 1, 1)][e1][60][1]
        scr.append({'which half first': 'five' if h == 'F' else 'four', 'sigma': sg, "rotor of copies 1, 2, 3 (copy 1 to copy 2: +1, to copy 3: -1)": rotor,
                    'frames a day of the thing named e of copy 1': f, 'rotor times sign of frames a day': rotor * (1 if f > 0 else -1)})
sec['rotor direction times advance, the four classes'] = scr
OUT['4_thirds'] = sec

# ================================================================== 5. APPENDED (second execution): a check of mine corrected, and four follow-ups
sec = {}
ALL128 = [(r, 1) for r in MEMB] + [(NEG[r], -1) for r in MEMB]
# my first check read "in" as "label above nought" also for mirror members, where a slot is in when the label is below nought
sec['the five changes the slot 4 label of every member and every mirror member'] = all(s4(FLm[r]) != s4(r) for r, sg in ALL128)
sec['the five turns slot 4 in/out over, read with the right sign on each side (in: label times side above nought)'] = all((sg * s4(FLm[r]) > 0) != (sg * s4(r) > 0) for r, sg in ALL128)
sec['slot 4 is in for these members of a copy'] = sorted({ROW[r]['mem'] for r in MEMB if s4(r) > 0})
# members that stand as mirror members
mov = [r for r in MEMB if fd[r] != 0]; rst = [r for r in MEMB if fd[r] == 0]
def times(r):
    c_ = Counter(cls3(HF[r][i][0]) for i in range(60)); return c_['member'], c_['mirror'], c_['other']
sec['moving members: 56; each stands as a member and as a mirror member for equal numbers of half-steps in a day'] = [len(mov), all(times(r)[0] == times(r)[1] for r in mov)]
sec['members at rest: 8; none ever stands as a mirror member'] = [len(rst), all(times(r)[1] == 0 for r in rst)]
sec['moving members: half-steps of 60 as member (= as mirror), tally'] = tally(times(r)[0] for r in mov)
sec['first half-step at which a moving member stands as a mirror member, tally'] = tally(next(i for i in range(61) if cls3(HF[r][i][0]) == 'mirror') for r in mov)
sec['by which half it first gets there: five (odd), four (even)'] = tally(('five' if next(i for i in range(61) if cls3(HF[r][i][0]) == 'mirror') % 2 else 'four') for r in mov)
# crossing between the sides, half-step by half-step, all 240 things over a day
cross = Counter()
for r in R:
    for i in range(1, 61):
        a_, b2 = cls3(HF[r][i - 1][0]), cls3(HF[r][i][0])
        if {a_, b2} == {'member', 'mirror'}: cross['five' if i % 2 else 'four'] += 1
sec['direct steps between member and mirror member over a day, all 240 things: by half'] = dict(cross)
# doublets against singlets in the day's sums
sec['frames a day summed over the weak-a-half eight and the weak-nought eight, copies 1..4'] = [[sum(fd[r] for r in copyset[k] if T3(r) != 0), sum(fd[r] for r in copyset[k] if T3(r) == 0)] for k in range(1, 5)]
# does any of the 32 turn the run round (g c = c^-1 g)?
def cF(x): return Gs(Fs(x))
def cFinv(x): return Fs(Gs(x))
rev = []
for bits in itertools.product((0, 1), repeat=4):
    def g(v, bits=bits):
        for bt, name in zip(bits, GN4):
            if bt: v = GENS[name](v)
        return tuple(v)
    gm = {r: g(r) for r in R}
    for sg in (1, -1):
        if all((gm[cF(x)[0]], sg * cF(x)[1]) == cFinv((gm[x[0]], sg * x[1])) for x in TEST):
            rev.append((' x '.join(n for bt, n in zip(bits, GN4) if bt) or 'identity') + (' frame kept' if sg == 1 else ' frame turned over'))
sec["which of the 32 (the chain's sixteen, frame kept or turned over) turn the run round (g c = c^-1 g)"] = rev
OUT['5_appended'] = sec

json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1, default=str, ensure_ascii=False)
print(json.dumps(OUT['0_checks'], indent=1))
print(json.dumps(OUT['5_appended'], indent=1, default=str, ensure_ascii=False))
for k in ():
    s_ = dict(OUT[k]); s_.pop('sixteen settings'); s_.pop("the chain's sixteen as renamings")
    print(json.dumps(s_, indent=1, default=str, ensure_ascii=False))
