from lib import *
C=sp.Matrix(C8); Ci=C.inv()
F8,G8,T8=bip(C8)
th=sp.Matrix(TH); rho=[th]
for _ in range(29): rho.append(T8*rho[-1])
rs={}
for j,r in enumerate(rho): rs[tuple(r)]=j; rs[tuple(-r)]=-j-100  # negatives as -(j+100)
def nm(s): 
    r=rs.get(tuple(s)); 
    return '.' if r is None else (str(r) if r>=0 else '-'+str(-r-100))
for N in (9,10,13,18,38):
    q=N-8; CN=cartan_N(N); _,_,T=bip(CN)
    print('N',N,'q',q)
    for i in range(1,min(q,4)+1):
        v=sp.Matrix(link_vec(i,N)); row=[]
        for m in range(0,16):
            e,a=decompose(list(v),N); row.append(nm(e)+':'+','.join(map(str,a[:6])))
            v=T*v
        print(' n_%d: '%i,' | '.join(row))
