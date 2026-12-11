"""Run 1430: E8's roots in eight wire coordinates; the tower's counts read there.
Exact integers and fractions only. Reads the certified root list P8 from the Lean file as data."""
import re, json, itertools
from fractions import Fraction as F
from collections import Counter

ROOT = "<local-path>"
out = {}

# Cartan matrix of E8, Bourbaki order (Mathlib's CartanMatrix.E 8): links 1-3, 3-4, 2-4, 4-5, 5-6, 6-7, 7-8
links = [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]
C = [[2 if i==j else 0 for j in range(8)] for i in range(8)]
for a,b in links:
    C[a-1][b-1] = C[b-1][a-1] = -1

# certified positive roots, read from Physics/E8/Storeys.lean (data)
src = open(f"{ROOT}/Physics/Tower/E8Storeys.lean").read()
m = re.search(r"def P8 : List \(List ℤ\) := \[(.*?)\]\]", src, re.S)
P8 = [tuple(int(x) for x in v.split(",")) for v in re.findall(r"\[([-0-9, ]+)\]", m.group(1)+"]")]
assert len(P8) == 120 and len(set(P8)) == 120
# own generator, as a cross-check
def refl(i, v):
    c = sum(C[i][j]*v[j] for j in range(8))
    w = list(v); w[i] -= c; return tuple(w)
S = {tuple(1 if j==i else 0 for j in range(8)) for i in range(8)}
front = set(S)
while front:
    new = {refl(i,v) for v in front for i in range(8)} - S
    S |= new; front = new
roots = sorted(S)
assert len(roots) == 240 and set(P8) | {tuple(-x for x in v) for v in P8} == S
out["own_generator_matches_P8"] = True

# wire coordinates, doubled: rows are 2*a_i
B = [[1,-1,-1,-1,-1,-1,-1,1],
     [2,2,0,0,0,0,0,0],
     [-2,2,0,0,0,0,0,0],
     [0,-2,2,0,0,0,0,0],
     [0,0,-2,2,0,0,0,0],
     [0,0,0,-2,2,0,0,0],
     [0,0,0,0,-2,2,0,0],
     [0,0,0,0,0,-2,2,0]]
gram = [[sum(B[i][k]*B[j][k] for k in range(8)) for j in range(8)] for i in range(8)]
out["gram_is_4_cartan"] = gram == [[4*C[i][j] for j in range(8)] for i in range(8)]
def wire(v): return tuple(sum(v[i]*B[i][k] for i in range(8)) for k in range(8))
def kind(w):
    nz = [x for x in w if x != 0]
    if len(nz) == 2 and all(abs(x) == 2 for x in nz): return "pair"
    if len(nz) == 8 and all(abs(x) == 1 for x in nz) and sum(1 for x in w if x < 0) % 2 == 0: return "half"
    return "other"
W = {v: wire(v) for v in roots}
kc = Counter(kind(w) for w in W.values())
out["kinds"] = dict(kc)
out["images_distinct"] = len(set(W.values())) == 240
pairs_all = set()
for i,j in itertools.combinations(range(8),2):
    for a in (2,-2):
        for b in (2,-2):
            w=[0]*8; w[i]=a; w[j]=b; pairs_all.add(tuple(w))
halves_all = {s for s in itertools.product((1,-1),repeat=8) if sum(1 for x in s if x<0)%2==0}
out["image_is_exactly_112_plus_128"] = set(W.values()) == pairs_all | halves_all

# P2: kind against the node-1 coefficient
out["half_iff_node1_odd"] = all((kind(W[v])=="half") == (v[0]%2==1) for v in roots)
out["by_node1_coefficient"] = {str(k): n for k,n in sorted(Counter(v[0] for v in roots).items())}
out["pair_kind_by_node1"] = {str(k): n for k,n in sorted(Counter(v[0] for v in roots if kind(W[v])=="pair").items())}

# P3: inverse: 2*e_k in simple-root coefficients (solve B^T x = 2 e_k with fractions)
def solve(A, b):
    n=len(A); M=[[F(A[i][j]) for j in range(n)]+[F(b[i])] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0: M[r]=[x-M[r][c]*y for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
BT = [[B[i][k] for i in range(8)] for k in range(8)]
inv = {}
for k in range(8):
    x = solve(BT, [2 if j==k else 0 for j in range(8)])   # e_k = sum x_i a_i
    inv[f"e{k+1}"] = [str(c) for c in x]
out["wire_in_simple_roots"] = inv
out["wire_uses_nodes"] = {k: [i+1 for i,c in enumerate(v) if c!="0"] for k,v in inv.items()}
theta = (2,3,4,6,5,4,3,2)
out["top_root_in_wires_doubled"] = wire(theta)

# P4: slabs
def storey(v): return max(i+1 for i in range(8) if v[i]!=0)
slab = {}
for n in range(1,9):
    ks = Counter(kind(W[v]) for v in roots if storey(v)==n)
    slab[n] = (ks["pair"], ks["half"])
out["slab_pair_half"] = {str(n): slab[n] for n in slab}
# first wire index: the highest wire a root touches
def topwire(w): return max(k+1 for k in range(8) if w[k]!=0)
out["pairs_first_using_wire_n"] = {str(n): sum(1 for v in roots if kind(W[v])=="pair" and topwire(W[v])==n) for n in range(1,9)}
out["roots_by_storey_and_kind_cumulative"] = {str(n): (sum(slab[k][0] for k in range(1,n+1)), sum(slab[k][1] for k in range(1,n+1))) for n in range(1,9)}

# P5: grading by the top root (inner product, via the Cartan form): v . theta = v C theta
def ip(u,v): return sum(u[i]*C[i][j]*v[j] for i in range(8) for j in range(8))
g = {}
for v in roots:
    g.setdefault(ip(v,theta), Counter())[kind(W[v])] += 1
out["by_top_root"] = {str(k): dict(c) for k,c in sorted(g.items())}

# P6: four 16s (coefficients on nodes 6,7,8) and three 27s (coefficients on nodes 7,8)
six = {}
for pat in [(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]:
    ks = Counter(kind(W[v]) for v in roots if (v[5],v[6],v[7])==pat)
    six[str(pat)] = dict(ks)
out["four_16s"] = six
tw = {}
for pat in [(1,0),(1,1),(-2,-1)]:
    ks = Counter(kind(W[v]) for v in roots if (v[6],v[7])==pat)
    tw[str(pat)] = dict(ks)
out["three_27s"] = tw

# P7: frames of eight mutually orthogonal root lines
pos = [v for v in roots if next(x for x in v if x!=0) > 0]
assert len(pos)==120
idx = {v:i for i,v in enumerate(pos)}
orth = [[ip(pos[i],pos[j])==0 for j in range(120)] for i in range(120)]
out["orthogonal_lines_per_line"] = sorted(set(sum(r) for r in orth))
frames = []
def ext(cur, cand):
    if len(cur)==8: frames.append(tuple(cur)); return
    for k,c in enumerate(cand):
        ext(cur+[c], [d for d in cand[k+1:] if orth[c][d]])
ext([], list(range(120)))
out["frames_total"] = len(frames)
ft = Counter(sum(1 for i in f if kind(W[pos[i]])=="pair") for f in frames)
out["frames_by_number_of_pair_roots"] = {str(k): n for k,n in sorted(ft.items())}
# all-pair frames against pairings of the wires
def pairing_of(f):
    ps = set()
    for i in f:
        w = W[pos[i]]; ps.add(tuple(k for k in range(8) if w[k]!=0))
    return frozenset(ps)
allpair = [f for f in frames if all(kind(W[pos[i]])=="pair" for i in f)]
pp = {pairing_of(f) for f in allpair}
out["all_pair_frames"] = len(allpair)
out["all_pair_frames_are_pairings_of_wires"] = all(len(p)==4 for p in pp) and len(pp)==len(allpair)
# all-half frames: do the supports of sign agreement form Hamming codes? count only
out["all_half_frames"] = sum(1 for f in frames if all(kind(W[pos[i]])=="half" for i in f))

# P8: copies of the wire frame: norm-4 lattice vectors in classes mod 2L. Work in doubled wire coordinates:
# lattice (doubled) = integer vectors, all even or all odd, with (sum of entries)/2 even; norm-4 means sum of squares 16.
n4 = []
for w in itertools.product(range(-4,5), repeat=8):
    if sum(x*x for x in w)!=16: continue
    par = {x%2 for x in w}
    if len(par)!=1: continue
    if (sum(w)//2)%2!=0: continue
    n4.append(w)
out["norm4_vectors"] = len(n4)
# classes mod 2L: w ~ w' iff (w-w')/2 in L (doubled coords: (w-w')/2 integer, all even or all odd, sum/2 even)
def inL(w):
    par={x%2 for x in w}
    return len(par)==1 and (sum(w)//2)%2==0
def cls_rep(w, reps):
    for r in reps:
        d=[a-b for a,b in zip(w,r)]
        if all(x%2==0 for x in d) and inL(tuple(x//2 for x in d)): return r
    return None
reps={}
for w in n4:
    r=cls_rep(w,reps)
    if r is None: reps[w]=1
    else: reps[r]+=1
out["wire_frames_in_E8"] = len(reps)
out["class_sizes"] = sorted(set(reps.values()))

# P9: chords as sign patterns
chords = list(itertools.product((0,1),repeat=8))
even = [c for c in chords if sum(c)%2==0]; odd=[c for c in chords if sum(c)%2==1]
kern = [c for c in chords if all(c[k]==c[k+4] for k in range(4))]
sp = lambda c: tuple(-1 if b else 1 for b in c)
out["chords"] = {"even": len(even), "odd": len(odd), "kernel": len(kern), "kernel_all_even": all(sum(c)%2==0 for c in kern),
                 "even_chords_that_are_roots": sum(1 for c in even if sp(c) in halves_all),
                 "odd_chords_that_are_roots": sum(1 for c in odd if sp(c) in halves_all),
                 "even_less_kernel": len(even)-len(kern)}
# with one slot's sign convention turned round (a NOT on wire 1 of the reading), odd chords become the roots
sp1 = lambda c: tuple((-1 if b else 1)*(-1 if k==0 else 1) for k,b in enumerate(c))
out["chords"]["odd_chords_roots_after_one_flip"] = sum(1 for c in odd if sp1(c) in halves_all)

json.dump(out, open(f"{ROOT}/sims/run1430/results.json","w"), indent=1, default=str)
for k,v in out.items(): print(k, ":", v)
