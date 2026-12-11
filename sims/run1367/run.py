"""Run 1367: the 64 ordered pairs of hops at rOne (the stack's two 9-dimensional mirrors) against the
split chi -> q chi c. Exact (whole numbers, fractions). One round. From the repo root:

    .venv/bin/python sims/run1367/run.py

Set-up code (frames, quaternion coordinates, L_q, R_q, blocks, copies) is COPIED from sims/run1365/run.py
(importing it would rewrite its results.json).
"""
import itertools, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tower import e8, stack  # noqa: E402

pair, ROOTS, RSET = e8.pair, e8.ROOTS, e8.ROOTSET
OUT = {}
def say(k, v):
    OUT[k] = v; print(k, ":", v)

F_v0 = [(0,1,0,0,-1,0,0,0),(0,1,0,0,1,0,0,0),(0,1,0,2,1,0,0,0),(0,1,2,2,1,0,0,0)]
rOne, rI, rJ, rK = (0,1,0,0,0,0,0,0),(0,0,1,0,0,0,0,0),(0,0,0,0,-1,0,0,0),(0,1,1,2,1,0,0,0)
UNITS = [rOne, rI, rJ, rK]
EIGHT = [(1,0,0),(-1,0,0),(1,1,0),(-1,-1,0),(1,1,1),(-1,-1,-1),(-3,-2,-1),(3,2,1)]
FIRST = [v for v in ROOTS if v[0]==0 and v[5]==0 and v[6]==0 and v[7]==0]
SECOND = [v for v in ROOTS if all(pair(v,r)==0 for r in FIRST)]
def dpat(fr, v): return tuple(pair(v,u) for u in fr)
def prod(p):
    o = 1
    for x in p: o *= x
    return o
def block(v):
    if v in FIRST: return "F"
    if v in SECOND: return "S"
    p = dpat(F_v0, v)
    if sorted(abs(x) for x in p) == [0,0,0,2]: return 0
    assert all(abs(x)==1 for x in p)
    return 1 if prod(p)==1 else 2
trip = lambda v: (v[5],v[6],v[7])
COPY = {t: [v for v in ROOTS if trip(v)==t] for t in EIGHT}
def qcoords(v): return tuple(F(pair(v,r),2) for r in UNITS)
def qmul(a,b):
    return (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
            a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0])
def qconj(a): return (a[0],-a[1],-a[2],-a[3])
def qbasis(m): return tuple(F(int(m==n)) for n in range(4))
def mat4(f):
    cols = [f(qbasis(m)) for m in range(4)]
    return [[cols[n][m] for n in range(4)] for m in range(4)]
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def app4(A,x): return tuple(sum(A[m][n]*x[n] for n in range(4)) for m in range(4))
I4 = [[F(int(i==j)) for j in range(4)] for i in range(4)]
neg4 = lambda A: [[-x for x in r] for r in A]
QU = {"i": qbasis(1), "j": qbasis(2), "k": qbasis(3)}
L4 = {q: mat4(lambda x,u=u: qmul(u,x)) for q,u in QU.items()}
R4 = {q: mat4(lambda x,u=u: qmul(x,u)) for q,u in QU.items()}
NINE = {}
for q in "ijk":
    for c in "ijk":
        for s in (1,-1):
            A = mul(L4[q], R4[c])
            NINE[(("+" if s>0 else "-")+q, c)] = A if s>0 else neg4(A)
def which_nine(A):
    return [f"{s}: x -> {q[1]} x {c}" if False else f"{q} x {c}" for (q,c),B in NINE.items() if B==A]
def qname(p):
    names = {}
    for sgn in (1,-1):
        for nm,u in (("1",(1,0,0,0)),("i",(0,1,0,0)),("j",(0,0,1,0)),("k",(0,0,0,1))):
            names[tuple(F(sgn*x) for x in u)] = ("+" if sgn>0 else "-")+nm
    return names.get(tuple(p)) or "(" + ",".join(str(x) for x in p) + ")"

# ------------------------------------------------ the eight halves of rOne and the 64 pairs
HALVES = [r for r in FIRST if pair(r, rOne)==1]
assert len(HALVES)==8
emb = lambda t: tuple(sum(t[m]*(rI,rJ,rK)[m][i] for m in range(3)) for i in range(8))
def tcoord(d):
    for t in itertools.product((-1,0,1),repeat=3):
        if emb(t)==d: return t
def cls(t):
    z = sum(x==0 for x in t); return {3:"nought",2:"face",1:"edge",0:"step"}[z]
def N(v): return qcoords(v)   # unit quaternion of a root of the first four

# 9-vector mirror in a vector r (general): v - (v C9 r) r  (r of square 2)
def mir9(r, v):
    c = stack.form(stack.C9, v, r)
    return tuple(v[i]-c*r[i] for i in range(9))
def hop9(n):   # the stack's hop: mirror in ofPair(-n, 1)
    r = stack.of_pair(e8.neg(n), 1)
    assert stack.form(stack.C9, r) == 2
    return lambda v: mir9(r, v)

# the composite as a 4x4 on quaternion coordinates: s_{n'} s_n
def refl4(n):
    q = N(n)
    return mat4(lambda x: tuple(x[m]-2*sum(x[k]*q[k] for k in range(4))*q[m] for m in range(4)))

rows = []
for n in HALVES:
    for n2 in HALVES:
        d = tuple(a-b for a,b in zip(n,n2)); t = tcoord(d)
        A = mul(refl4(n2), refl4(n))     # first hop n, then hop n'
        # check against the 9-dim mirrors on all 240 roots at frame 0: E8 part = A on first-four coordinates
        h1, h2 = hop9(n), hop9(n2)
        frames = {}
        for v in ROOTS:
            w = h2(h1(stack.of_pair(v,0)))
            x = stack.w_of(w)
            # E8 part of w = v moved by the first four's map: compare first-four coordinates and the rest
            qv = qcoords(v); qw = qcoords(tuple(x))
            assert qw == app4(A, qv), "E8 part differs"
            rest_v = tuple(v[i]-sum(qv[m]*UNITS[m][i] for m in range(4)) for i in range(8))
            rest_w = tuple(x[i]-sum(qw[m]*UNITS[m][i] for m in range(4)) for i in range(8))
            assert rest_v == rest_w
            frames.setdefault(w[8],0); frames[w[8]] += 1
        # p, q with A x = p x q
        p = qmul(N(n2), qconj(N(n))); qq = qmul(qconj(N(n)), N(n2))
        LR = mul(mat4(lambda x,p=p: qmul(p,x)), mat4(lambda x,qq=qq: qmul(x,qq)))
        assert LR == A, "p x q form"
        order = 1; B = A
        while B != I4: B = mul(B,A); order += 1
        # action on the 8 copies' sixteen roots: kept copies, kept half blocks
        kept_copy = 0; kept_block = 0; lines_img = {}
        for tc in EIGHT:
            ok_c = True; ok_b = True
            for v in COPY[tc]:
                # image root: apply the E8 composite = reflections; use 9-dim result
                w = stack.w_of(h2(h1(stack.of_pair(v,0))))
                w = tuple(int(x) for x in w)
                assert w in RSET
                ok_c &= trip(w)==tc
                ok_b &= block(w)==block(v)
            kept_copy += ok_c; kept_block += ok_b
        # a half block's four lines (copy (1,0,0), both blocks): image lines
        info = {}
        for b in (1,2):
            H = [v for v in COPY[(1,0,0)] if block(v)==b]
            lines = {max(qcoords(v), tuple(-x for x in qcoords(v))) for v in H}
            img = {max(app4(A,l), tuple(-x for x in app4(A,l))) for l in lines}
            info[b] = {"lines_kept": img==lines, "n_lines": len(lines)}
        rows.append({"n": tuple(str(x) for x in N(n)), "n2": tuple(str(x) for x in N(n2)),
                     "diff": t, "class": cls(t), "p": qname(p), "q": qname(qq), "order": order,
                     "A": A, "nine": which_nine(A), "frame_at_h": 2 - pair(n,n2),
                     "frames_on_240": dict(sorted(frames.items())), "copies_kept": kept_copy,
                     "blocks_kept_of_8": kept_block, "lines": info})
say("n_pairs", len(rows))
say("all_E8_parts_match_the_nine_dim_mirrors_and_pxq_form", True)  # asserts above passed
say("copies_kept_all", all(r["copies_kept"]==8 for r in rows))
say("blocks_kept_all", all(r["blocks_kept_of_8"]==8 for r in rows))
say("lines_kept_all", all(r["lines"][b]["lines_kept"] for r in rows for b in (1,2)))
say("frame_at_h_matches_FairHops(0,1,2,3)", all(r["frame_at_h"] == sum(x!=0 for x in r["diff"]) for r in rows))
by = {}
for r in rows: by.setdefault(r["diff"], []).append(r)
summary = {}
for t, rs in sorted(by.items()):
    summary[str(t)] = {"class": rs[0]["class"], "pairs": len(rs), "orders": sorted({r["order"] for r in rs}),
                       "in_nine": [r["nine"] for r in rs],
                       "p_q": sorted({(r["p"], r["q"]) for r in rs}),
                       "frames_on_240": rs[0]["frames_on_240"]}
say("by_difference", summary)
# axis verdicts
verdict = {}
for ax, nm in (((1,0,0),"i"),((0,1,0),"j"),((0,0,1),"k")):
    rs = by[ax] + by[tuple(-x for x in ax)]
    nin = [r for r in rs if r["nine"]]
    verdict[nm] = {"pairs": len(rs), "orders": sorted({r["order"] for r in rs}), "in_nine": len(nin),
                   "verdict": "NOT REFUTED" if len(nin)==len(rs) else "REFUTED"}
say("axis_verdicts", verdict)
# edges and steps: which composites
edge = {str(t): sorted({(r["p"],r["q"], tuple(r["nine"])) for r in rs}) for t, rs in by.items() if rs[0]["class"]=="edge"}
say("edge_composites", edge)
# the other half block: the same 4x4 map acts on both blocks' lines
say("other_block_same_map", "the composite is one 4x4 map of the first four's coordinates, the same on both half blocks (lines_kept_all above)")
# order question for steps: composite vs products of three axis maps (reflections-based?) -- by p,q only
steps = {str(t): [(r["p"], r["q"], r["order"]) for r in rs] for t, rs in by.items() if rs[0]["class"]=="step"}
say("step_composites", steps)
# step pairs: are the two orders of one pair inverse? and the composite of pair (n,n') vs (n',n)
inv = all(mul(next(r for r in rows if r["n"]==a["n2"] and r["n2"]==a["n"])["A"], a["A"]) == I4 for a in rows)
say("reversed_pair_is_inverse", inv)
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w") as fh:
    json.dump({"summary": OUT, "rows": rows}, fh, indent=1, default=str)
