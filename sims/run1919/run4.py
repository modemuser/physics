import os, math
from collections import Counter, defaultdict
from fractions import Fraction as F
from lib import *
out = open(os.path.join(HERE, 'out4.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n')
roots = e8_roots()
rec = {}
for a in roots:
    v = lift(a,0,0); g=[]; lev=[0]
    for t in range(30):
        v2 = apply(v, TICK9); g.append(-(dec(v2)[1]-dec(v)[1])); v = v2; lev.append(dec(v)[1])
    E_ = g.count(0); rec[a] = dict(g=g, E=E_, Q=30-E_, f=sum(g), sq=sum(z*z for z in g), lev=lev,
        absum=sum(abs(z) for z in g), big=sum(1 for z in g if abs(z)==2))
tot = len(roots)
sumQ = sum(rec[a]['Q'] for a in roots); sumsq = sum(rec[a]['sq'] for a in roots); sumE = sum(rec[a]['E'] for a in roots)
P('sum Q over 240 =', sumQ, ' mean omega = Q/30 averaged =', F(sumQ, 240*30), '; mean alpha =', F(sumE, 240*30))
P('sum of squared bits over 240 =', sumsq, ' mean g^2 =', F(sumsq, 240*30), '(= 1/2: CRY-1208)')
P('sum |g| =', sum(rec[a]['absum'] for a in roots), ' mean |g| =', F(sum(rec[a]['absum'] for a in roots), 7200))
P('roots with a bit of size 2:', sum(1 for a in roots if rec[a]['big']), ' sq = Q + 3*big? ', all(rec[a]['sq'] == rec[a]['Q'] + 3*rec[a]['big'] for a in roots))
P('sq == Q for', sum(1 for a in roots if rec[a]['sq']==rec[a]['Q']), 'roots; sq != Q for', sum(1 for a in roots if rec[a]['sq']!=rec[a]['Q']), '(all class (14,16)?', all((rec[a]['E'],rec[a]['Q'])==(14,16) for a in roots if rec[a]['sq']!=rec[a]['Q']), ')')
P('\nclass | n | f values | u=(Q-E)/30 | f/30 | alpha omega | 4 alpha omega | N=E/Q | (2 omega)^2 | sq | sq/30 | f^2/30 | cos^2 th = 1-u^2 rational square?')
byc = defaultdict(list)
for a in roots: byc[(rec[a]['E'],rec[a]['Q'])].append(a)
def issq(fr):
    n,d = fr.numerator, fr.denominator
    return math.isqrt(n)**2 == n and math.isqrt(d)**2 == d
for cl in sorted(byc):
    E_,Q_ = cl; al=F(E_,30); om=F(Q_,30); u=om-al; L_ = byc[cl]
    fs = sorted(set(rec[a]['f'] for a in L_)); sqs = sorted(set(rec[a]['sq'] for a in L_))
    P(cl, len(L_), fs, 'u=%s'%u, 'alpha*omega=%s'%(al*om), '4ao=%s'%(4*al*om), 'N=%s'%(F(E_,Q_)), '(2om)^2=%s'%((2*om)**2), 'sq=%s'%sqs, 'sq/30=%s'%(F(sqs[0],30)), 'f^2/30=%s'%[F(f*f,30) for f in fs], '4ao rational square:', issq(4*al*om), ' N rational square:', issq(F(E_,Q_)) if Q_ else None)
# candidates: is any quadratic root invariant equal to (2 omega)^2 = Q^2/225 per root?
P('\ncandidates for a quadratic quantity equal to (2 omega)^2 = Q^2/225 or to omega or alpha*omega, per root (number of roots matched out of 240):')
cands = {
 'sq/30 == omega': lambda a: F(rec[a]['sq'],30) == F(rec[a]['Q'],30),
 'f^2/30 == omega': lambda a: F(rec[a]['f']**2,30) == F(rec[a]['Q'],30),
 'f^2/900*? == (2om)^2': lambda a: F(rec[a]['f']**2, 1) == F(rec[a]['Q']**2, 225)*900/4 ,
 'f^2 == Q^2/225 *? (u^2*900 vs f^2)': lambda a: rec[a]['f']**2 == ((rec[a]['Q']-rec[a]['E']))**2,
 'f == Q-E (day sum = Q-E)': lambda a: rec[a]['f'] == rec[a]['Q']-rec[a]['E'],
 '|f| == |Q-E|': lambda a: abs(rec[a]['f']) == abs(rec[a]['Q']-rec[a]['E']),
 'sq == Q': lambda a: rec[a]['sq'] == rec[a]['Q'],
 'sq == Q^2/225': lambda a: F(rec[a]['sq']) == F(rec[a]['Q']**2,225),
 '<a,b>^2/<b,b> == 4EQ/30 ?': lambda a: F(rec[a]['f']**2,30) == F(4*rec[a]['E']*rec[a]['Q'],30*30),
}
for k, fn in cands.items(): P('  %-45s %d' % (k, sum(1 for a in roots if fn(a))))
# the relation of f to Q-E: f = sum of signed bits; Q-E = (#nonzero) - (#zero): different quantities
P('\nsigned f vs u*30 = Q-E by class (f from <Tvec,a>):')
for cl in sorted(byc): P('  ', cl, 'f in', sorted(set(rec[a]['f'] for a in byc[cl])), ' Q-E =', cl[1]-cl[0])
# <a,theta>-type quantities: sum over ticks of <W^t a, theta>^2 = sq ; also sum of products of consecutive bits
P('\nsum of g_t g_{t+1} by class (autocorrelation, cyclic):')
for cl in sorted(byc):
    vals = sorted(set(sum(rec[a]['g'][t]*rec[a]['g'][(t+1)%30] for t in range(30)) for a in byc[cl])); P('  ', cl, vals)
