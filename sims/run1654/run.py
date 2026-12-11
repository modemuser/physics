from lib54 import *
rng=np.random.default_rng(54)
OUT={}
# sanity: F orthogonal, A^T, A(-k)^{-1}
k=rng.uniform(-2,2,3)
A=lambda k: prod_order(k,(0,1,2))
B_V=lambda k: prod_order(k,(2,1,0))
print('F orthogonal',max(abs(F(a,k[a]).T@F(a,k[a])-np.eye(4)).max() for a in range(3)))
print('A(k)^T = A(k)^-1',abs(A(k).T-np.linalg.inv(A(k))).max(),' V*b = A(-k)^T',abs(B_V(k)-A(-k).T).max(),' = A(-k)^-1',abs(B_V(k)-np.linalg.inv(A(-k))).max())
print('A^T(k) = xyz(-k):',abs(A(k).T-prod_order(k,(2,1,0),-1)).max())
cands={}
names={ (0,1,2,1):'A(k)',(0,1,2,-1):'A(-k) [probe]',(2,1,0,-1):'A(k)^T=A(k)^-1',(2,1,0,1):'A(-k)^T=A(-k)^-1 [V*]'}
for G,gn in ((L,'L'),(R,'R')):
    for o in ORD:
        for s in (1,-1):
            key=(*o,s); nm=names.get(key,'ord%d%d%d s%+d'%(o[0],o[1],o[2],s)) if gn=='L' else 'R-type ord%d%d%d s%+d'%(o[0],o[1],o[2],s)
            cands[(gn,o,s)]=nm
rows=[]
for (gn,o,s),nm in cands.items():
    Bb=(lambda k,o=o,s=s,gn=gn: prod_order(k,o,s,L if gn=='L' else R))
    Ufun=tick(lambda k: prod_order(k,(0,1,2)),Bb)
    r=analyse(Ufun,rng); r['name']=nm; rows.append(r)
    print(nm.ljust(26),{k:v for k,v in r.items() if k!='name'})
OUT['candidates']=rows
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
