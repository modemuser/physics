from common import *
import sympy as sp, time
t0=time.time()
negidx = {NEG[h]: n for n, h in enumerate(HP)}   # HM root -> index of its opposite in HP
pairs = [pair_of(h) for h in HP]
print('pair of HM root vs pair of its opposite HP root:', [(pair_of(m), pair_of(HP[negidx[m]])) for m in HM][:4])
c = {p: sp.Symbol('c_%d%d' % p) for p in pairs}; cb = {p: sp.Symbol('cb_%d%d' % p) for p in pairs}
Sg_u = signs(HP, Su, Tu); Sg_e = signs(HM, Se, Te); Sg_d = signs(HM, Sd, Td)
Mu = sp.zeros(5, 5)
for r in range(5):
    for s in range(5):
        for hn in range(10):
            if Sg_u[r, s, hn]: Mu[r, s] += int(Sg_u[r, s, hn]) * c[pairs[hn]]
# HM root index hm -> coefficient conj of c on opposite
def coefM(hm): return cb[pairs[negidx[HM[hm]]]]
ML = sp.zeros(5, 10); Md = sp.zeros(10, 5)
for r in range(5):
    for s in range(10):
        for hn in range(10):
            if Sg_e[r, s, hn]: ML[r, s] += int(Sg_e[r, s, hn]) * coefM(hn)
for r in range(10):
    for s in range(5):
        for hn in range(10):
            if Sg_d[r, s, hn]: Md[r, s] += int(Sg_d[r, s, hn]) * coefM(hn)
print('rows of ML: objects', [LAB[i]['tlp'][1] for i in Te], ' cols pairs', [pair_of(i) for i in Se])
print('Mu (rows target ubar objects, cols source Q objects):'); sp.pprint(Mu)
print('ML 5x10 (rows e^c object a, cols lepton pair):'); sp.pprint(ML)
print('Md 10x5 (rows d^c-bar pairs, cols Q objects):'); sp.pprint(Md)
Mdt = Md.T
print('Md^T entries equal ML up to sign?', all(sp.simplify(Mdt[i,j]-ML[i,j])==0 or sp.simplify(Mdt[i,j]+ML[i,j])==0 for i in range(5) for j in range(10)), 'Se pairs==Td pairs', [pair_of(i) for i in Se]==[pair_of(i) for i in Td], [LAB[i]['tlp'][1] for i in Te]==[LAB[i]['tlp'][1] for i in Sd])
# sign-gauge: D1 Mu D2 skew
S5 = np.array([[sp.Poly(Mu[r,s]).coeffs()[0] if Mu[r,s]!=0 else 0 for s in range(5)] for r in range(5)], dtype=int)
print('sign matrix Mu = S5 * h_ab\n', S5)
gauges=[]
for d1 in itertools.product((1,-1),repeat=5):
    for d2 in itertools.product((1,-1),repeat=5):
        A=np.array([[d1[r]*S5[r,s]*d2[s] for s in range(5)] for r in range(5)])
        if (A==-A.T).all(): gauges.append((d1,d2))
print('n skew gauges', len(gauges), gauges[0])
d1,d2=gauges[0]
Hs = sp.Matrix(5,5,lambda r,s: d1[r]*Mu[r,s]*d2[s])   # skew, entries +-c
print('skew matrix h~ (c-symbols with signs):'); sp.pprint(Hs)
assert (Hs+Hs.T)==sp.zeros(5,5)
# Hermitian conjugate of symbolic matrix: transpose and swap c<->cb
swap = {**{c[p]: cb[p] for p in pairs}, **{cb[p]: c[p] for p in pairs}}
def dag(M): return M.T.xreplace(swap)
s2 = sum(c[p]*cb[p] for p in pairs)
MMd = (ML*dag(ML)).applyfunc(sp.expand)
Gam = (s2*sp.eye(5) - MMd).applyfunc(sp.expand)
HH = (Hs*dag(Hs)).applyfunc(sp.expand)
ok=False
for dd in itertools.product((1,-1),repeat=5):
    Dm=sp.diag(*dd)
    for name,G2 in (('HsHs^dag',HH),('conj',HH.xreplace(swap)),('T',HH.T)):
        if (Dm*G2*Dm - Gam).applyfunc(sp.expand)==sp.zeros(5,5):
            print('MM^dag = s^2 I - D (%s) D with D=%s'%(name,dd)); ok=True; break
    if ok: break
print('identity MM^dag = s^2 I - D hh^dag D found:', ok)
# lepton-vs-up gauge: is ML the Hodge dual? sub-Pfaffians
def pf4(A, idx):
    i,j,k,l = idx
    return A[i,j]*A[k,l]-A[i,k]*A[j,l]+A[i,l]*A[j,k]
Pf = [pf4(Hs, [x for x in range(5) if x!=i]) for i in range(5)]
Pfb = [sp.expand(p.xreplace(swap)) for p in Pf]
P = sp.expand(sum(sp.expand(a)*b for a,b in zip(Pf,Pfb)))
print('Pf_i =', [sp.expand(p) for p in Pf])
# char poly check of HH = Hs Hs^dag : det(l - HH) =? l (l^2 - s2 l + P)^2
l=sp.Symbol('l')
cp = sp.expand((l*sp.eye(5)-HH).det(method='berkowitz'))
target = sp.expand(l*(l**2 - s2*l + P)**2)
print('char poly of h h^dag = l (l^2 - s^2 l + P)^2 (symbolic, 20 independent symbols):', sp.expand(cp-target)==0, ' time', time.time()-t0)
import pickle
json.dump({'Mu':str(Mu),'ML':str(ML),'Md':str(Md),'Hs':str(Hs),'S5':S5.tolist(),'n_skew_gauges':len(gauges),'identity_found':ok,'charpoly_ok':bool(sp.expand(cp-target)==0),'Pf':[str(sp.expand(p)) for p in Pf],'pairs':[str(p) for p in pairs]}, open('p2.json','w'), indent=1)
