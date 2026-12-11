"""H-048: Lohitsiri-Tong's setting. Hypercharges per multiplet (left-handed Weyl fields):
Q (3,2), u^c (3b,1), d^c (3b,1), L (1,2), e^c (1,1), and optionally nu^c (1,1).
Conditions: SU(3)^2 U(1), SU(2)^2 U(1), U(1)^3, grav^2 U(1). Solved exactly by sympy over Q.
Then the tower's charges read off the sixteen roots (tower/sixteen.py): Y6/6 on the plus set, and every
colour- and weak-blind five-slot charge."""
import sys, json, itertools
sys.path.insert(0, '<local-path>')
import sympy as sp
from fractions import Fraction as Fr
Q, u, dd, L, e, n = sp.symbols('Q u d L e n')
def conds(nu=True):
    c3 = 2*Q + u + dd
    c2 = 3*Q + L
    cub = 6*Q**3 + 3*u**3 + 3*dd**3 + 2*L**3 + e**3 + (n**3 if nu else 0)
    grav = 6*Q + 3*u + 3*dd + 2*L + e + (n if nu else 0)
    return c3, c2, cub, grav
out = {}
# --- without nu^c, gravity NOT imposed (Lohitsiri-Tong's main setting)
c3, c2, cub, grav = conds(False)
sub = {dd: -2*Q - u, L: -3*Q}
cubr = sp.expand(cub.subs(sub))
fermat = sp.expand(e**3 + (u - 2*Q)**3 - (u + 4*Q)**3)
print('cubic after the linear conditions:', sp.factor(cubr), '  equals e^3 + (u-2Q)^3 - (u+4Q)^3:', sp.expand(cubr - fermat) == 0)
out['noNu_cubic'] = str(sp.factor(cubr)); out['noNu_is_fermat'] = bool(sp.expand(cubr - fermat) == 0)
# trivial solutions of x^3 + y^3 = z^3 with x = e, y = u - 2Q, z = u + 4Q: xyz = 0 (Fermat n = 3 for the rest, Euler)
triv = {}
for name, eq in (('z=0 (u = -4Q)', sp.Eq(u + 4*Q, 0)), ('y=0 (u = 2Q)', sp.Eq(u - 2*Q, 0)), ('x=0 (e = 0)', sp.Eq(e, 0))):
    s = sp.solve([eq, cubr], [u, e], dict=True) if name != 'x=0 (e = 0)' else sp.solve([eq, cubr], [e, Q], dict=True)
    sols = []
    for so in s:
        full = {Q: so.get(Q, Q), u: so.get(u, u), e: so.get(e, e)}
        full[dd] = sp.expand((-2*Q - u).subs(full)); full[L] = sp.expand((-3*Q).subs(full))
        g = sp.expand(grav.subs(full))
        sols.append(dict(assign={str(k): str(v) for k, v in full.items()}, grav=str(g)))
    triv[name] = sols
    print(name, sols)
out['noNu_trivial_solutions'] = triv
# no other rational solutions with xyz != 0: Euler/Fermat n = 3 (cited, not computed); a search as a check
hits = []
R = range(-30, 31)
for x_, y_ in itertools.product(R, R):
    z3 = x_**3 + y_**3
    zr = round(abs(z3)**(1/3)) * (1 if z3 >= 0 else -1)
    for zz in (zr - 1, zr, zr + 1):
        if zz**3 == z3 and x_*y_*zz != 0: hits.append((x_, y_, zz))
out['noNu_nontrivial_integer_hits_|x|,|y|<=30'] = hits
print('nontrivial integer solutions of x^3+y^3=z^3 with |x|,|y| <= 30:', hits)
# --- with nu^c, all four conditions
c3, c2, cub, grav = conds(True)
sub = {dd: -2*Q - u, L: -3*Q, n: 6*Q - e}
assert sp.expand(grav.subs({dd: -2*Q - u, L: -3*Q})) == sp.expand(6*Q - e - (6*Q - e)) + sp.expand(grav.subs({dd: -2*Q - u, L: -3*Q}))
gr = sp.expand(grav.subs({dd: -2*Q - u, L: -3*Q}))
print('gravity after linear:', gr)
sub = {dd: -2*Q - u, L: -3*Q, n: sp.solve(gr, n)[0]}
cubn = sp.factor(sp.expand(cub.subs(sub)))
print('cubic with nu^c, after the linear conditions:', cubn)
out['nu_cubic_factored'] = str(cubn)
branches = sp.solve(cubn, u, dict=True)
out['nu_branches'] = []
for br in branches:
    full = {Q: Q, e: e, u: br[u]}
    full[dd] = sp.expand((-2*Q - u).subs(full)); full[L] = -3*Q; full[n] = sp.expand(sub[n].subs(full))
    out['nu_branches'].append({str(k): str(v) for k, v in full.items()})
    print('branch:', {str(k): v for k, v in full.items()})
out['nu_Q0_branch'] = 'Q = 0: L = 0, d = -u, n = -e, u and e free (vector-like)'
# check the Q = 0 branch
qz = {Q: 0, L: 0, dd: -u, n: -e}
assert all(sp.expand(cc.subs(qz)) == 0 for cc in conds(True))
# --- the tower's charges
from tower import sixteen
rows = sixteen.table()
names = ['Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c']
member = {'u': 'Q', 'd': 'Q', 'u^c': 'u^c', 'd^c': 'd^c', 'nu': 'L', 'e': 'L', 'e^c': 'e^c', 'nu^c': 'nu^c'}
def per_multiplet(w):
    vals = {}
    for r in rows:
        q = Fr(sum(w[a] for a in r['plus']))
        vals.setdefault(member[r['name']], set()).add(q)
    return vals
Yt = per_multiplet([Fr(x, 6) for x in sixteen.Y6])
print('tower hypercharge per multiplet:', {k: [str(v) for v in s] for k, s in Yt.items()})
assert all(len(s) == 1 for s in Yt.values())
Yd = {k: list(s)[0] for k, s in Yt.items()}
ass = {Q: Yd['Q'], u: Yd['u^c'], dd: Yd['d^c'], L: Yd['L'], e: Yd['e^c'], n: Yd['nu^c']}
out['tower_Y'] = {k: str(v) for k, v in Yd.items()}
out['tower_Y_anomalies'] = [str(sp.nsimplify(cc.subs(ass))) for cc in conds(True)]
print('tower Y anomaly sums (c3, c2, cubic, grav):', out['tower_Y_anomalies'])
# the tower's colour- and weak-blind charges read off the roots: w = (a, a, a, b, b) on the plus set
a_, b_ = sp.symbols('a b')
def pm_sym(w):
    vals = {}
    for r in rows:
        q = sum(w[k] for k in r['plus'])
        vals.setdefault(member[r['name']], set()).add(sp.expand(q))
    return vals
cw = pm_sym([a_, a_, a_, b_, b_])
print('colour- and weak-blind root charge per multiplet:', cw)
ok_multiplet = all(len(s) == 1 for s in cw.values())
cwd = {k: list(s)[0] for k, s in cw.items()}
assg = {Q: cwd['Q'], u: cwd['u^c'], dd: cwd['d^c'], L: cwd['L'], e: cwd['e^c'], n: cwd['nu^c']}
an = [sp.factor(sp.expand(cc.subs(assg))) for cc in conds(True)]
print('anomaly sums of (a,a,a,b,b):', an)
out['root_charge_(a,a,a,b,b)'] = {k: str(v) for k, v in cwd.items()}
out['root_charge_(a,a,a,b,b)_anomalies'] = [str(x) for x in an]
# traceless: 3a + 2b = 0 -> multiple of Y.  General (a,a,a,b,b) = trace part + traceless part; trace part = constant on the 16
# the plane span{Y, B-L} and the root charges without trace: w = (a,a,a,b,b) - (3a+2b)/5 (1,1,1,1,1) acts as the D5 Cartan part
tr = (3*a_ + 2*b_)/5
cw0 = pm_sym([a_ - tr]*3 + [b_ - tr]*2)
# the plus-set sum of a constant c over the 16 is c*|plus|, which is not constant; the D5 Cartan part is (w.s)/2 with s the signs
def cartan_part(w):
    vals = {}
    for r in rows:
        s = r['five_signs']
        q = sp.Rational(1, 2)*sum(w[k]*s[k] for k in range(5))
        vals.setdefault(member[r['name']], set()).add(sp.expand(q))
    return vals
cp = cartan_part([a_, a_, a_, b_, b_])
print('D5 Cartan part (w.s)/2 of (a,a,a,b,b):', cp)
cpd = {k: list(s)[0] for k, s in cp.items()}
assc = {Q: cpd['Q'], u: cpd['u^c'], dd: cpd['d^c'], L: cpd['L'], e: cpd['e^c'], n: cpd['nu^c']}
anc = [sp.factor(sp.expand(cc.subs(assc))) for cc in conds(True)]
print('anomaly sums of the Cartan part:', anc)
out['cartan_part'] = {k: str(v) for k, v in cpd.items()}; out['cartan_part_anomalies'] = [str(x) for x in anc]
# is the Cartan-part plane equal to branch 1 (span{Y, B-L})?  Express branch 1 at (Q, e) and match
br1 = out['nu_branches']
json.dump(out, open('<local-path>', 'w'), indent=1)
