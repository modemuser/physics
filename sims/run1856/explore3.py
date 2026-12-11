from setup import *
th=THETA8
ok=all(GAIN[i]==ip8(np.array(ROOTS[i]).dot(0)+W_MAT@np.array(ROOTS[i]),th) for i in range(240))
print('GAIN = <W a, theta>:',ok)
# inverse tick
Ti=np.rint(np.linalg.inv(Tm[0].astype(float))).astype(np.int64)
Winv=np.rint(np.linalg.inv(W_MAT.astype(float))).astype(np.int64)
good=0;gi=[]
for i,r in enumerate(ROOTS):
    img=Ti@np.r_[np.array(r),np.zeros(4,dtype=np.int64)]
    assert (img[:8]==Winv@np.array(r)).all(), (i,img)
    gi.append(img[8:])
print(set(tuple(x) for x in gi[:5]), [ (tuple(x)) for x in gi[:3]])
# is it g_inv * n_0 ? 
n0=np.eye(4,dtype=np.int64)[0]
print(all((gi[i]==gi[i][0]*n0).all() for i in range(240)), [int(gi[i][0]) for i in range(8)], [int(ip8(Winv@np.array(ROOTS[i]),th)) for i in range(8)])
# colour cyclic check
y=lambda i:[float(v) for v in RA['labels'][i]['y'][:3]]
print(all(np.allclose(y(Widx[i]), np.roll(y(i),1)) for i in range(240)))
gin=np.array([int(gi[i][0]) for i in range(240)])
alt=np.array([ip8(Winv@np.array(r),th) for r in ROOTS])
print((gin==alt).all(), (gin==-GAIN).all(), (gin==-alt).all(), collections.Counter(gin.tolist()))
# relation to forward: <W^-1 a,theta> = GAIN[W^-2 a]
Wi=[None]*240
for i in range(240): Wi[Widx[i]]=i
print(all(alt[i]==GAIN[Wi[Wi[i]]] for i in range(240)), all(alt[i]==ip8(np.array(ROOTS[i]),th) *0+alt[i] for i in range(240)))
print('<a,theta> == gain of W^-1 a:', all(ip8(np.array(ROOTS[i]),th)==GAIN[Wi[i]] for i in range(240)))
a0=np.array([ip8(np.array(r),th) for r in ROOTS])
print('gin == -<a,theta>:',(gin==-a0).all(),' gin==<a,theta>',(gin==a0).all())
