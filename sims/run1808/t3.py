from common import *
def desc(R):
    s=''
    for i in range(3):
        j=int(np.argmax(abs(R[i]))); s+=('+' if R[i,j]>0 else '-')+'xyz'[j]
    return s
m=0.3
q=rnd_q(8)
def scan(fn,n,name):
    print(name)
    for typ in ['same','inv','csame','cinv']:
        out=[]
        for iR,R in enumerate(OCT):
            pairs=[]
            for x in q:
                A=fn(x); B=fn(R@x)
                if typ in('inv','cinv'): B=B.conj().T
                if typ in('csame','cinv'): A=A.conj()
                pairs.append((A,B))
            N,s=nullsp_fast(pairs,n)
            if len(N): out.append((desc(R),len(N)))
        print(' ',typ,len(out),out)
scan(lambda x:U0k(2*x),16,'massless pair diag(VL,VR)')
scan(lambda x:W16(x,m),16,'massive pair')
