"""Run 1812: the row, rho and the cuts at every storey E9..E16 (exact). See lab_notes.md."""
import sys, itertools, json
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from math import comb, factorial
import numpy as np, sympy as sp
from base import roots as R8, Tvec
out = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

theta = (2, 3, 4, 6, 5, 4, 3, 2)
tau8 = {1: (Fr(1,2),1,1,Fr(3,2),1,1,0,0), 2: (Fr(1,2),1,1,Fr(3,2),1,1,1,0), 3: (Fr(1,2),1,1,Fr(3,2),1,1,1,1),
        4: (Fr(-3,2),-2,-3,Fr(-9,2),-4,-3,-2,-1)}
EDG = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]

class Storey:
    def __init__(self, N):
        self.N = N; self.d = N - 9; d = self.d
        C = np.zeros((N, N), dtype=np.int64)
        for i in range(N): C[i, i] = 2
        for a, b in EDG + [(k, k+1) for k in range(8, N)]: C[a-1, b-1] = C[b-1, a-1] = -1
        self.C = C
        self.seats = d + 4
        # vectors as tuples of Fractions
        e = lambda k: tuple(Fr(1 if i == k-1 else 0) for i in range(N))
        self.e = e
        d1 = tuple(Fr(v) for v in theta + (1,) + (0,)*(N-9))
        delta = [d1]
        for j in range(d): delta.append(self.lin((1, delta[-1]), (1, e(10+j))))
        self.n = [self.lin((-1, x)) for x in delta]          # d+1 links
        self.w = self.lin(*[(1, x) for x in self.n])
        self.tau = [self.ext(tau8[j]) for j in (1,2,3,4)]
        self.E = self.tau[:3] + [self.lin((1, self.tau[3]), (-1, nj)) for nj in self.n]
        self.rho = self.lin((1, self.w), (-d, self.tau[3]))
        self.b = self.ext(tuple(Tvec))
    def ext(self, v8): return tuple(Fr(x) for x in tuple(v8) + (0,)*(self.N-8))
    def lin(self, *terms): return tuple(sum(Fr(c)*Fr(v[i]) for c, v in terms) for i in range(self.N))
    def ip(self, x, y):
        N = self.N; C = self.C
        return sum(Fr(x[i])*int(C[i, j])*Fr(y[j]) for i in range(N) for j in range(N) if C[i, j])
    def refl(self, k, x):
        c = sum(int(self.C[k-1, j])*x[j] for j in range(self.N)); x = list(x); x[k-1] -= c; return tuple(x)
    def smat(self, k):
        M = np.eye(self.N, dtype=np.int64); M[k-1, :] -= self.C[k-1, :]; return M
    # permutation -> word (nodes 7..N), sigma(E_a) = E_{pi(a)} (0-based pi)
    def word_of(self, pi):
        cur = list(pi); ws = []
        while True:
            pos = {v: i for i, v in enumerate(cur)}
            for i in range(self.seats - 1):
                if pos[i+1] < pos[i]:
                    k = 7 + i; ws.append(k)
                    cur = [i+1 if v == i else (i if v == i+1 else v) for v in cur]; break
            else: break
        return ws
    def wmat(self, ws):
        M = np.eye(self.N, dtype=np.int64)
        for k in ws: M = M @ self.smat(k)
        return M

def run_storey(N, full=True):
    St = Storey(N); d = St.d; m = St.seats; ip = St.ip
    r = {}
    say(f"\n=== E{N}: d = {d}, links d+1 = {d+1}, seats d+4 = {m} ===")
    # 1. row, rho
    Gm = [[ip(a, b) for b in St.E] for a in St.E]
    orth = all(Gm[i][j] == (1 if i == j else 0) for i in range(m) for j in range(m))
    diff = all(tuple(Fr(int(x)) for x in St.e(6+a)) == St.lin((1, St.E[a]), (-1, St.E[a-1])) or False for a in range(1, 1))  # placeholder
    diffok = all(St.e(6+a) == St.lin((1, St.E[a]), (-1, St.E[a-1])) for a in range(1, m))   # alpha_{6+a} = E_{a+1}-E_a, a=1..m-1
    Gn = [[ip(a, b) for b in St.n] for a in St.n]
    gramJ = all(Gn[i][j] == (0 if i == j else -1) for i in range(d+1) for j in range(d+1))
    rhoE = [ip(St.rho, x) for x in St.E]
    rr = ip(St.rho, St.rho)
    tau4ok = St.tau[3] == St.lin(*[(1, St.E[3+j]) for j in range(d+1)], (1, St.rho))
    G9 = sp.Matrix(m+1, m+1, lambda i, j: sp.Rational(*(Gm[i][j].as_integer_ratio())) if i < m and j < m else (sp.Rational(*(rhoE[i if j == m else j].as_integer_ratio())) if (i == m) != (j == m) else sp.Rational(*(rr.as_integer_ratio()))))
    ev = G9.eigenvals(multiple=True)
    sig = (sum(1 for x in ev if x > 0), sum(1 for x in ev if x < 0), sum(1 for x in ev if x == 0))
    # span(tau,n) rank
    rk = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in v] for v in St.tau + St.n]).rank()
    say(f"1. row orthonormal: {orth}; alpha_(6+a) = E_(a+1) - E_a for a=1..{m-1}: {diffok}; link Gram = 1-J: {gramJ}")
    say(f"   <rho,E_a> = {[str(x) for x in rhoE]}; <rho,rho> = {rr} (expected -d = {-d}); rho = w - d tau_4; signature (+,-,0) of Gram(row, rho) = {sig}; det = {G9.det()}; rank span(tau,n) = {rk} (= d+5 = {d+5})")
    say(f"   tau_4 = E_4+..+E_{m} + rho: {tau4ok}; <w,w> = {ip(St.w, St.w)} (= -d(d+1) = {-d*(d+1)})")
    dayread = [ip(St.b, x) for x in St.E]; dayrho = ip(St.b, St.rho)
    say(f"   day readings <b,E_a> = {[str(x) for x in dayread]}; <b,rho> = {dayrho}")
    r.update(orth=orth, diffok=diffok, gramJ=gramJ, rho_norm=str(rr), sig=sig, tau4ok=tau4ok, rank=int(rk), dayread=[str(x) for x in dayread], dayrho=str(dayrho))
    # 2. cuts
    cuts = list(itertools.combinations(range(m), d+1))   # link seat sets (0-based); generations = complement
    assert len(cuts) == comb(m, 3)
    # E8 root matrix (ints), and nodes >= 10 fix E8 root set
    R = np.array([list(v) + [0]*(N-8) for v in R8], dtype=np.int64)  # (240,N)
    Rset = set(map(tuple, R.tolist()))
    fixE8 = {k: set(map(tuple, (R @ St.smat(k).T).tolist())) == Rset for k in range(7, N+1)}
    say(f"2. nodes 7..{N} preserving E8's root set: {[k for k, v in fixE8.items() if v]} (expected 7, 8 and 10..{N}; not 9)")
    r['fixE8'] = [k for k, v in fixE8.items() if v]
    ok_gram = ok_int = ok_null = ok_img = ok_rho = True; images = set(); words_len = []
    Evec2 = np.array([[int(2*x) for x in v] for v in St.E], dtype=np.int64)
    nvec = np.array([[int(x) for x in v] for v in St.n], dtype=np.int64)
    rho2 = np.array([int(2*x) for x in St.rho], dtype=np.int64)
    Cn = St.C
    for S in cuts:
        Sset = set(S); gens = [a for a in range(m) if a not in Sset]
        pi = gens + list(S)            # sigma(E_a) = E_pi(a): seats 0,1,2 -> gens, 3.. -> S (increasing)
        ws = St.word_of(pi); words_len.append(len(ws)); M = St.wmat(ws)
        # check action on the row and rho (doubled coordinates)
        img_rows = (M @ Evec2.T).T
        ok_img &= all((img_rows[a] == Evec2[pi[a]]).all() for a in range(m)) and bool(((M @ rho2) == rho2).all())
        v = sum(Evec2[b] for b in S) + rho2
        assert all(((v - Evec2[a]) % 2 == 0).all() for a in S)
        links = [(v - Evec2[a]) // 2 for a in S]
        # Gram, null
        L = np.array(links); Gl = L @ Cn @ L.T
        ok_gram &= all(Gl[i, j] == (0 if i == j else -1) for i in range(d+1) for j in range(d+1))
        # sigma(n_j) = links as sets
        imgn = sorted(map(tuple, (M @ nvec.T).T.tolist())); ok_null &= imgn == sorted(map(tuple, L.tolist()))
        images.add(frozenset(map(tuple, (R @ M.T).tolist())))
    stab = factorial(m) // len(images)
    say(f"   cuts C({m},3) = {len(cuts)}; sigma_pi (word in s_7..s_{N}) maps row -> row by pi and fixes rho: {ok_img}; links n_(S,a) = v_S - E_a have Gram 1-J: {ok_gram}; "
        f"equal sigma_pi(n_j) as sets (hence integral, null, imaginary roots as W-images): {ok_null}")
    say(f"   distinct E8's: {len(images)} (= C({m},3) = {comb(m,3)}: {len(images) == comb(m,3)}); stabiliser order (d+4)!/{len(images)} = {stab} (= 3!(d+1)! = {6*factorial(d+1)}: {stab == 6*factorial(d+1)}); max word length {max(words_len)}")
    r.update(cuts=len(cuts), ok_img=bool(ok_img), ok_gram=bool(ok_gram), ok_null=bool(ok_null), distinctE8=len(images), stab=stab)
    # day alike
    alike = [S for S in cuts if len({dayread[a] for a in S}) == 1]
    say(f"   cuts whose link seats the day reads alike: {len(alike)}" + (f" -> {[tuple(a+1 for a in S) for S in alike]}" if len(alike) < 8 else "") + f"; day on our link seats: {sorted({str(dayread[a]) for a in range(3, m)})}")
    r['alike'] = len(alike); r['alike_sets'] = [[a+1 for a in S] for S in alike[:6]]
    return St, r, cuts

RES['storeys'] = {}
Sts = {}
for N in (9, 10, 11, 12, 13, 14, 16):
    St, r, cuts = run_storey(N); RES['storeys'][N] = r; Sts[N] = St

# ---------------- 3. E9
say("\n=== 3. E9: the four cuts ===")
St = Sts[9]; m = 4
R = np.array([list(v) + [0]*(St.N-8) for v in R8], dtype=np.int64); Rset = set(map(tuple, R.tolist()))
b = St.b; E9 = {}
Evec2 = np.array([[int(2*x) for x in v] for v in St.E], dtype=np.int64); rho2 = np.array([int(2*x) for x in St.rho], dtype=np.int64)
tau42 = np.array([int(2*x) for x in St.tau[3]], dtype=np.int64)
rows = []
for c in range(4):
    pi = [a for a in range(4) if a != c] + [c]
    ws = St.word_of(pi); M = St.wmat(ws)
    link = (Evec2[c] + rho2) // 2 - Evec2[c] // 2 if False else (rho2) // 2
    n1 = np.array([int(x) for x in St.n[0]], dtype=np.int64)
    sn1 = M @ n1
    t4S = (M @ tau42) // 2
    t4expect = (Evec2[c] + 2*rho2) // 2  # E_c + rho in doubled/2? E_c doubled = Evec2; E_c + rho = (Evec2[c] + rho2)/2
    t4expect = (Evec2[c] + rho2) // 2
    gens_read = [str(ip_) for ip_ in [St.ip(b, St.E[a]) for a in range(4) if a != c]]
    shared = sum(1 for x in set(map(tuple, (R @ M.T).tolist())) if x in Rset)
    rows.append(dict(c=c+1, word=ws, link_is_rho=bool((sn1 == rho2//2).all() or (sn1 == np.array([int(x) for x in St.rho])).all()),
                     tau4S_is_Ec_plus_rho=bool((t4S == t4expect).all()), gens=[a+1 for a in range(4) if a != c],
                     day_on_generations=gens_read, shared_roots_with_ours=shared, nodes_used=sorted(set(ws))))
    say(f"   cut {c+1}: word {ws} (nodes {sorted(set(ws))}); sigma(n_1) = rho: {rows[-1]['link_is_rho']}; sigma(tau_4) = E_{c+1} + rho: {rows[-1]['tau4S_is_Ec_plus_rho']}; generations = seats {rows[-1]['gens']}; day reads {gens_read} on them; roots shared with our E8: {shared}")
imgs9 = {frozenset(map(tuple, (R @ St.wmat(St.word_of([a for a in range(4) if a != c] + [c])).T).tolist())) for c in range(4)}
say(f"   distinct E8's: {len(imgs9)}; all link vectors n_(S,c) = rho = n_1: True if link_is_rho for all: {all(x['link_is_rho'] for x in rows)}; all words use only nodes 7,8,9: {all(set(x['nodes_used']) <= {7,8,9} for x in rows)}")
say(f"   |S4| = 24 = 4 cuts x |S3 x S1| = 4 x 6: stabiliser of our E8 in <s7,s8,s9>: order {24//len(imgs9)}")
RES['E9'] = rows

# ---------------- 4. E16
say("\n=== 4. E16: 165 x 70 four-link lattices, embeddings ===")
S16 = Sts[16]; N = 16; m = 11
seats = list(range(m))
cuts8 = list(itertools.combinations(seats, 8))
Evec2 = np.array([[int(2*x) for x in v] for v in S16.E], dtype=np.int64); rho2 = np.array([int(2*x) for x in S16.rho], dtype=np.int64)
Cn = S16.C
# vector for R (7-subset): v_R = sum_{b in R} E_b + rho  (integers)
Rsubs = list(itertools.combinations(seats, 7)); idxR = {Rr: i for i, Rr in enumerate(Rsubs)}
V2 = np.array([sum((Evec2[b] for b in Rr), np.zeros(N, dtype=np.int64)) + rho2 for Rr in Rsubs]); assert (V2 % 2 == 0).all(); V = V2 // 2
# consistency: n_{S,a} built from Weyl images in run_storey equals v_{S\a}: check for one cut via word
GramV = V @ Cn @ V.T
say(f"   330 vectors v_R (R a 7-subset of the 11 seats) = sum E_b + rho_16; all null: {all(GramV[i,i]==0 for i in range(330))}; Gram of vectors of the same 8-set S (R=S\\a): -1 off diagonal: "
    f"{all(GramV[idxR[tuple(sorted(set(S)-{a}))], idxR[tuple(sorted(set(S)-{c}))]] == -1 for S in cuts8 for a in S for c in S if a != c)}")
pairs = []   # (S, T): S 8-set, T 4-subset of S
for S in cuts8:
    for T in itertools.combinations(S, 4): pairs.append((S, T))
say(f"   (S,T) pairs: {len(pairs)} = 165 x 70 = {165*70}")
def key4(S, T): return frozenset(idxR[tuple(sorted(set(S)-{a}))] for a in T)
keys = {key4(S, T) for S, T in pairs}
say(f"   distinct sets of four link vectors: {len(keys)}")
# gram check 1-J on four-subsets, all pairs
okG = True
for S, T in pairs:
    ii = [idxR[tuple(sorted(set(S)-{a}))] for a in T]; Gq = GramV[np.ix_(ii, ii)]
    okG &= all(Gq[i, j] == (0 if i == j else -1) for i in range(4) for j in range(4))
say(f"   every four-link lattice has Gram 1-J_4 (E12's): {okG}")
# distinct Q-spans: rref via sympy-free fractions on 4x12 coords (E_b indicator + rho)
def rref_key(rowsv):
    M = [list(map(Fr, rr)) for rr in rowsv]; piv = 0; nr = len(M); nc = len(M[0])
    for c in range(nc):
        p = next((i for i in range(piv, nr) if M[i][c] != 0), None)
        if p is None: continue
        M[piv], M[p] = M[p], M[piv]; pv = M[piv][c]; M[piv] = [x/pv for x in M[piv]]
        for i in range(nr):
            if i != piv and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f*y for x, y in zip(M[i], M[piv])]
        piv += 1
        if piv == nr: break
    return tuple(tuple(r_) for r_ in M)
def coordrow(Rr): return [1 if b in Rr else 0 for b in seats] + [1]
spans = set()
for S, T in pairs:
    spans.add(rref_key([coordrow(sorted(set(S)-{a})) for a in T]))
say(f"   distinct Q-spans of the 11550 four-link lattices: {len(spans)}")
# E8's: distinct among 165
R16 = np.array([list(v) + [0]*(N-8) for v in R8], dtype=np.int64)
E8im = {}
for S in cuts8:
    gens = [a for a in seats if a not in S]; pi = gens + list(S)
    M = S16.wmat(S16.word_of(pi)); E8im[S] = (frozenset(map(tuple, (R16 @ M.T).tolist())), M)
say(f"   distinct E8's among the 165 cuts: {len({v[0] for v in E8im.values()})}")
# own-cut orthogonality and extra orthogonal pairs
A = {S: (np.array([ [int(x) for x in (np.eye(N, dtype=np.int64)[i])] for i in range(8)]) @ E8im[S][1].T) for S in cuts8}  # images of simple roots 1..8 (rows)
orth_all = 0; orth_own = 0; extra = {}
VCn = V @ Cn  # (330,N)
orth_sets = {}
for S in cuts8:
    O = (A[S] @ VCn.T)  # (8,330)
    ok = (O == 0).all(axis=0); orth_sets[S] = set(np.nonzero(ok)[0].tolist())
nvec_own = {S: {idxR[tuple(sorted(set(S)-{a}))] for a in S} for S in cuts8}
say(f"   own-cut check: the 8 vectors v_(S\\a) are orthogonal to E8 of cut S: {all(nvec_own[S] <= orth_sets[S] for S in cuts8)}; number of the 330 vectors orthogonal to E8_G: min/max {min(len(x) for x in orth_sets.values())}/{max(len(x) for x in orth_sets.values())}")
# pairs (E8_G, L) over all 11550 lattices
tot = 0; by_own = 0
for S0 in cuts8:
    for S, T in pairs:
        ii = key4(S, T)
        if ii <= orth_sets[S0]:
            tot += 1; by_own += (S0 == S)
say(f"   pairs (E8 of cut S0, four-link lattice (S,T) among the 11550) with L orthogonal to E8_S0: {tot}; with S0 = S: {by_own}")
RES['E16'] = dict(pairs=len(pairs), distinct_sets=len(keys), spans=len(spans), distinct_E8=len({v[0] for v in E8im.values()}), orth_pairs=tot, own_pairs=by_own, gram_ok=bool(okG))
# embedding of E12, E13, E14 cuts
say("   -- embedding of E_m cuts (m = 12, 13, 14) in the 11550 pairs --")
def inE(vecs, mm): return all((v[mm:] == 0).all() for v in vecs)
emb = {}
for mm in (12, 13, 14, 15, 16):
    cnt = 0; pair_in = 0
    for S, T in pairs:
        vs = [V[idxR[tuple(sorted(set(S)-{a}))]] for a in T]
        if inE(vs, mm):
            cnt += 1
    # E8 images inside E_mm
    e8in = sum(1 for S in cuts8 if all(all(x == 0 for x in rt[mm:]) for rt in list(E8im[S][0])[:240]))
    both = 0
    for S, T in pairs:
        if S0_ok := (all(all(x == 0 for x in rt[mm:]) for rt in E8im[S][0])):
            vs = [V[idxR[tuple(sorted(set(S)-{a}))]] for a in T]
            both += inE(vs, mm)
    emb[mm] = dict(lattices_in_Em=cnt, own_E8_in_Em=e8in, own_pairs_both_in_Em=both)
    say(f"   E{mm}: own-cut pairs (S,T) whose four links lie in the E{mm} root lattice: {cnt}; cuts whose E8 lies in E{mm}: {e8in}; pairs with both: {both}")
RES['E16']['embedding'] = emb
# direct E12 -> E16 embedding of the 35 four-link lattices
S12 = Sts[12]; cuts12 = list(itertools.combinations(range(7), 4)); match = 0; counts_in = []
E12E2 = np.array([[int(2*x) for x in v] for v in S12.E], dtype=np.int64); rho12_2 = np.array([int(2*x) for x in S12.rho], dtype=np.int64)
for S in cuts12:
    v = sum((E12E2[b] for b in S), np.zeros(12, dtype=np.int64)) + rho12_2; links12 = [(v - E12E2[a])//2 for a in S]
    links16 = [np.concatenate([l, np.zeros(4, dtype=np.int64)]) for l in links12]
    key = {tuple(l.tolist()) for l in links16}
    cand = [(S8, T) for S8, T in pairs if {tuple(V[idxR[tuple(sorted(set(S8)-{a}))]].tolist()) for a in T} == key]
    counts_in.append(len(cand))
    if cand: match += 1
    last = cand
say(f"   E12's 35 four-link lattices (computed in E12, padded with zeros) found among the 11550 pairs: {match}; number of (S,T) each equals: {sorted(set(counts_in))}; example S12={tuple(a+1 for a in cuts12[0])} -> (S8,T)={[(tuple(a+1 for a in x), tuple(a+1 for a in y)) for x, y in last]}")
RES['E16']['E12_embedding'] = dict(found=match, multiplicity=sorted(set(counts_in)))
# E12 E8's are the E16 E8's of the same generation seats
same = 0
for S in cuts12:
    gens = [a for a in range(7) if a not in S]; pi12 = gens + list(S)
    M12 = S12.wmat(S12.word_of(pi12)); im12 = {tuple(list(x) + [0]*4) for x in (np.array([list(v)+[0]*4 for v in R8]) @ M12.T).tolist()}
    S16cut = tuple(sorted(list(S) + [7, 8, 9, 10])); same += (frozenset(im12) == E8im[S16cut][0])
say(f"   E8 of an E12 cut = the E16 E8 of the cut S u {{8..11}} (same generations): {same} of 35")
RES['E16']['E8_same'] = same
# our 70
ours = tuple(range(3, 11)); say(f"   our eight links: seats 4..11; their 70 four-lattices pair with E8 of generations {{1,2,3}}; E12 cuts' lattices pair with generations in {{1..7}}")
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(out))
