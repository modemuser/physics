from obj import *
F8,G8,T8=bip(C8)
th=sp.Matrix(TH); rho=[th]
for _ in range(29): rho.append(T8*rho[-1])
ridx={}
for j,r in enumerate(rho): ridx[tuple(r)]=j; ridx[tuple(-r)]=-(j+1)  # negative => -rho_j as -(j+1)
def ix(v):
    v=tuple(v)
    if all(x==0 for x in v): return 'z'
    return ridx.get(v,'?')
for N in (19,28,36):
    d=build(N)
    print(N,'shadow idx',[ix(d['S'][:,i]) for i in range(d['q'])])
    print(N,'E8 part of T n_i',[ix(e) for e in d['En']])
    # E8 part of n_i itself in the E_N orthogonal decomposition: projection onto E8 span (orthogonal) = 0 by orthogonality
    print(N,'det G',d['G'].det(), 'rank',d['G'].rank())
