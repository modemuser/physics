import sys
sys.path.insert(0,"<local-path>")
from lib import *
import pickle
C=sp.Matrix(C8); Ci=C.inv()
def build(N):
    q=N-8; CN=sp.Matrix(cartan_N(N)); _,_,T=bip(cartan_N(N))
    ns=[sp.Matrix(link_vec(i,N)) for i in range(1,q+1)]
    G=sp.Matrix(q,q,lambda i,j:(ns[i].T*CN*ns[j])[0])
    L=sp.zeros(q,8)
    for j in range(8):
        v=list(T[:,j]); e,a=decompose(v,N)
        for i in range(q): L[i,j]=a[i]
    S=(Ci*L.T)  # columns shadows (E8 simple-root coords)
    En=[]; Tn=[]
    for i in range(q):
        v=list(T*ns[i]); e,a=decompose(v,N); En.append(sp.Matrix(e)); Tn.append(sp.Matrix(v))
    return dict(N=N,q=q,CN=CN,T=T,ns=ns,G=G,S=S,En=En,Tn=Tn)
if __name__=="__main__":
    for N in (12,19):
        d=build(N); print(N,d['G'].tolist() if N<14 else d['G'][:4,:4].tolist()); print('shadows',[list(d['S'][:,i]) for i in range(min(3,d['q']))]); print('En',[list(e) for e in d['En'][:3]])
        print('Tn0',list(d['Tn'][0]))
