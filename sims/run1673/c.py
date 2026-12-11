import sys; sys.path.insert(0,'<local-path>')
from lib70 import *
import pickle, json
A,Ds,S8,c8,c12=pickle.load(open('AD.pkl','rb'))
names={Midx[r]:stdname(r) for r in Mp}
cvecs={Midx[r]:cvec(r) for r in Mp}
D=Ds[(0,1)]
# mate pairs: member indices mi (0..15) with partner
mate={}
for mi in range(16):
    # find partner via D copy 0
    j=int(np.nonzero(D[mi])[0][0]); mate[mi]=j
pairs=sorted(set(tuple(sorted((i,mate[i]))) for i in range(16)))
print(len(pairs),pairs)
res={}
for (x,y) in pairs:
    # L member x, R member y ; matrix over copies: rows (x,al) cols (y,be)
    Mx=np.array([[A[16*a+x,16*b+y] for b in range(4)] for a in range(4)])
    Dx=np.array([[D[16*a+x,16*b+y] for b in range(4)] for a in range(4)])
    print(names[x],names[y],'type',cvecs[x][1:3],'\nA block\n',Mx.astype(int),'\nD block\n',Dx.astype(int))
    res[(x,y)]=(Mx,Dx)
pickle.dump(res,open('blocks.pkl','wb'))
