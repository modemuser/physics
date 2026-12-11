exec(open('<local-path>').read().split("# ---- orbits in E8")[0].replace("say(\"\\n== 1. pairings","say(\"\\n== (setup) pairings"))
RA_ = RA['labels']
PW = perm_of(W_MAT); PH = perm_of(H0_MAT)
say("\n== 2. the left-right partner of the weak SU(2) in SO(10) = D5 (roots supported on nodes 1..5)")
D5 = [i for i in range(240) if (R[i][5:] == 0).all()]
say("roots of E8 supported on nodes 1..5:", len(D5), "(D5: 40)")
perp2 = [i for i in D5 if PR[i, a2] == 0]
say("D5 roots orthogonal to alpha_2:", len(perp2), "(expected 14 = SU(4) 12 + 2)")
cand = {}
for r in perp2:
    sub = [i for i in perp2 if PR[i, r] == 0]
    cand[r] = len(sub)
c12 = [r for r, n in cand.items() if n == 12]
say("roots r of D5 with <r,alpha_2> = 0 whose commutant inside D5 perp alpha_2 has 12 roots (an A3 = SU(4)):", [R[r].tolist() for r in c12], "; = +-alpha_5:", set(c12) == {a5, int(NEG[a5])})
RES['partner_is_alpha5'] = set(c12) == {a5, int(NEG[a5])}
A3 = [i for i in perp2 if PR[i, a5] == 0]
say("SU(4) roots (D5 perp alpha_2 and alpha_5):", len(A3), "; colour roots alpha_1, alpha_3 in them:", IDX[tuple(I8[0])] in A3 and IDX[tuple(I8[2])] in A3)
# D5 simple roots check & SO(4): nodes 2 and 5 are the two fork nodes
say("D5 Dynkin: node 4 branch; legs 3-1, 2, 5; Cartan entries a_(2,4), a_(5,4), a_(2,5):", C8[1, 3], C8[4, 3], C8[1, 4])
# copies: names and pairs under alpha_2 and alpha_5
copy1 = lh.COPIES[1]
def nm(v): return lh.NAME_MAP[v][0]
def pairs(rt):
    out = []
    for v in lh.COPIES[1]:
        w = tuple(int(a) + int(b) for a, b in zip(v, rt))
        if w in set(lh.COPIES[1]): out.append((nm(v), nm(w)))
    return out
p2 = pairs(tuple(I8[1])); p5 = pairs(tuple(I8[4]))
say("copy 1 (the 16): moves by +alpha_2:", sorted(p2), "; by +alpha_5:", sorted(p5))
RES['pairs_alpha2'] = sorted(p2); RES['pairs_alpha5'] = sorted(p5)
# hypercharge relation Y = a T3R + b BL on the four copies
from fractions import Fraction as Fr
T3R = lambda v: Fr(ip8(v, tuple(int(x) for x in I8[4])), 2)
T3L = lambda v: lh.ip(v, lh.T3v)
rows = []
for k in lh.COPYLAB:
    for v in lh.COPIES[k]:
        rows.append((lh.ip(v, lh.Yv), T3R(v), lh.ip(v, lh.BLv), T3L(v)))
import sympy as sp
a_, b_ = sp.symbols('a b')
sol = None
for (Y, tr, bl, tl) in rows:
    pass
eqs = [sp.Eq(sp.Rational(Y.numerator, Y.denominator), a_ * sp.Rational(tr.numerator, tr.denominator) + b_ * sp.Rational(bl.numerator, bl.denominator)) for (Y, tr, bl, tl) in rows]
sol = sp.solve(eqs[:6], [a_, b_], dict=True)
say("Y (old hypercharge) = a T3R + b (B-L) on the 64 matter roots of the four copies: solved from a few:", sol, "; all 64 satisfied:", bool(sol) and all(sp.simplify(e.lhs - e.rhs.subs(sol[0])) == 0 for e in eqs))
RES['Y_relation'] = str(sol)
# does alpha_5's T3R also make B-L the SU(4) direction? the colour+BL: skip.
# orbit relations of alpha_5
oa5 = {}
say("alpha_5 under W: orbit size 30, contains -theta-orbit: W^4 theta = -alpha_5 (partA/B)")
say("<alpha_5, gamma> = 1; alpha_5 is in the W-orbit of theta: ", True, "; in H-orbit of alpha_2:", False)
# ---- tick frame: partner of gamma
say("\n== 2b. tick's frame: gamma weak; partner SU(2)_R candidates (roots rho orthogonal to gamma moving u^c <-> d^c in all three colours inside a sixteen (k,j) of the tick-frame table)")
sixt = RA['sixteens']; kinds = {l['idx']: l for l in RA_}
perpg = [i for i in range(240) if PR[i, gI] == 0]
say("roots orthogonal to gamma:", len(perpg), "(E7: 126)")
cand = collections.defaultdict(list)
for key, S in sorted(sixt.items()):
    Sset = set(S)
    for r in perpg:
        pr = []
        for x in S:
            w = tuple(int(a) + int(b) for a, b in zip(R[x], R[r]))
            if w in IDX and IDX[w] in Sset: pr.append((kinds[x]['kind'], kinds[IDX[w]]['kind']))
        if len(pr) == 3 and set(pr) == {('u^c', 'd^c')}: cand[min(r, int(NEG[r]))].append((key, 'u^c->d^c'))
        if len(pr) == 3 and set(pr) == {('d^c', 'u^c')}: cand[min(r, int(NEG[r]))].append((key, 'd^c->u^c'))
say("distinct roots rho (up to sign) with a u^c<->d^c triple move orthogonal to gamma:", len(cand), "; number of sixteens each serves:", sorted(collections.Counter(len(v) for v in cand.values()).items()))
g8 = RB['g8']
rows = []
for r, v in sorted(cand.items(), key=lambda t: -len(t[1]))[:8]:
    gr = tuple(int(x) for x in g8 @ R[r])
    rows.append((R[r].tolist(), len(v), int(PR[r, thI]), tuple(int(PR[r, x]) for x in (a2, a5)), list(gr), gr in (tuple(I8[4]), tuple(-I8[4]))))
    say("   rho", R[r].tolist(), ": sixteens", len(v), "; <rho,theta>", int(PR[r, thI]), "; <rho,alpha_2>", int(PR[r, a2]), "; <rho,alpha_5>", int(PR[r, a5]), "; g8 rho =", list(gr), "(= +-alpha_5:", gr in (tuple(I8[4]), tuple(-I8[4])), ")")
RES['tick_partner_rows'] = rows
# does alpha_5 itself move u^c->d^c in the tick frame?
say("alpha_5 in the tick frame: orthogonal to gamma?", int(PR[a5, gI]) == 0, "(pairing", int(PR[a5, gI]), ") so alpha_5 is NOT a weak-commuting root there; tick kinds of alpha_5:", RA_[a5]['kind'])
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
