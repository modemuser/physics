from common import *
def desc(R):
    s=''
    for i in range(3):
        j=int(np.argmax(abs(R[i]))); s+=('+' if R[i,j]>0 else '-')+'xyz'[j]
    return s
def order(R):
    M=np.eye(3);
    for n in range(1,13):
        M=M@R
        if np.allclose(M,np.eye(3)): return n
q=rnd_q(10)
for typ in ['same','inv']:
    print(typ)
    for iR,R in enumerate(OCT):
        pairs=[]
        for x in q:
            A=V8(x); B=V8(R@x)
            if typ=='inv': B=B.T
            pairs.append((A,B))
        N,s=nullsp(pairs,8)
        if len(N):
            U=N[0]; sv=np.linalg.svd(U,compute_uv=False)
            print(iR,desc(R),'det',round(np.linalg.det(R)),'ord',order(R),'sv',sv.min()/sv.max())
