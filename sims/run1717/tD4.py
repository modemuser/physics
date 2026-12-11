from lib17 import *
import json
rng=np.random.default_rng(81); KS=[rng.uniform(-3,3,3) for _ in range(6)]
def minsv(T1,T2,typ):
    # solve W T2(-k) = T1(k)^{-1} W   (typ 'inv')  or W T2(-k)=T1(k) W (typ 'dir')
    rows=[]
    for k in KS:
        A=T1(k).T if typ=='inv' else T1(k); B=T2(-k)
        rows.append(np.kron(np.eye(8),B.T)-np.kron(A,np.eye(8)))
    s=np.linalg.svd(np.vstack(rows),compute_uv=False); return s[-1], int((s<1e-9).sum())
fam={}
fam['I']={'xyz':lambda k:TI(k,(0,1,2)),'zyx':lambda k:TI(k,(2,1,0))}
for d in range(3):
    fam['IIa d%d'%d]={'xyz':(lambda d:lambda k:TII(k,(0,1,2),d))(d),'zyx':(lambda d:lambda k:TII(k,(2,1,0),d))(d)}
    fam['IIb d%d'%d]={'xyz':(lambda d:lambda k:TIIb(k,(0,1,2),d,'fwd'))(d),'zyx':(lambda d:lambda k:TIIb(k,(2,1,0),d,'fwd'))(d)}
res={}
for nm,h in fam.items():
    for a,b in (('xyz','zyx'),('xyz','xyz'),('zyx','zyx')):
        r=[minsv(h[a],h[b],t) for t in ('inv','dir')]
        print(nm,'T1=%s(k), T2=%s(-k):'%(a,b),'inverse-type min sv %.2e (null dim %d); direct-type %.2e (%d)'%(r[0][0],r[0][1],r[1][0],r[1][1]))
        res[nm+' '+a+b]=r
# cross-delta partners for II: T1 = xyz d_i , T2 = zyx d_j
for kind in ('IIa','IIb'):
    for i in range(3):
        for j in range(3):
            f1=fam['%s d%d'%(kind,i)]['xyz']; f2=fam['%s d%d'%(kind,j)]['zyx']
            r=minsv(f1,f2,'inv')
            if r[1]>0: print(kind,'xyz d%d with zyx d%d: inverse-type intertwiner null dim %d (min sv %.1e)'%(i,j,r[1],r[0]))
