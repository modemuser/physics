import sys; sys.path.insert(0,'<local-path>')
from sixlib import *
import pickle, itertools
NAME=pickle.load(open('<local-path>','rb'))
XS=[x(v) for v in UP]; XI={xx:i for i,xx in enumerate(XS)}
def colour(xv): return tuple(xv[i]-sum(xv[:3])/3 for i in range(3))
print("== the 4 elements of W(D5) with colour opposite on all 16: (permutation of slots, sign flips)")
for perm in itertools.permutations(range(5)):
    for F in itertools.product([1,-1],repeat=5):
        if F.count(-1)%2: continue
        g=lambda xv: tuple(F[i]*xv[perm[i]] for i in range(5))
        if all(all(a+b==0 for a,b in zip(colour(xx),colour(g(xx)))) for xx in XS):
            Qk=all(q(Qw,xx)+q(Qw,g(xx))==0 for xx in XS)
            mp=[NAME[UP[XI[g(xx)]]] for xx in XS]
            print("perm",perm,"flips",[i for i in range(5) if F[i]==-1],"Q kept:",Qk,"  e.g. u_L ->",[NAME[UP[XI[g(xx)]]] for xx in XS if NAME[UP[XI[xx]]]=='u_L'][0], " e_L ->",[NAME[UP[XI[g(xx)]]] for xx in XS if NAME[UP[XI[xx]]]=='e_L'][0])
# single reflections in the 240 roots, acting on Up (v -> v - <v,r> r) : image in Up or Down?
print("== single root reflections s_r on Up")
from collections import Counter
cnt=Counter()
for r in ROOTS:
    imgs=[sub(v,tuple(form(v,r)*a for a in r)) for v in UP]
    inU=sum(1 for i in imgs if i in set(UP)); inD=sum(1 for i in imgs if i in set(DOWN))
    okcol=all(all(a+b==0 for a,b in zip(colour(x(v)),colour(x(i)))) for v,i in zip(UP,imgs) if i in set(UP))
    cnt[(inU,inD,okcol)]+=1
print("(images in Up, images in Down, colour-opposite where in Up):count ->",dict(cnt))
# storey turns T_n = M_n ... M_1 acting on coordinate vectors; image of Up
def mirror(i,v):
    p=form(v,tuple(int(j==i) for j in range(8))); return tuple(v[j]-p*(1 if j==i else 0) for j in range(8))
print("== storey turns T_n (mirror of node 1 first ... node n last) on Up")
UPs=set(UP); DOWNs=set(DOWN)
for n in range(1,9):
    imgs=[]
    for v in UP:
        w=v
        for i in range(n): w=mirror(i,w)
        imgs.append(w)
    inU=sum(i in UPs for i in imgs); inD=sum(i in DOWNs for i in imgs)
    colopp=sum(all(a+b==0 for a,b in zip(colour(x(v)),colour(x(i)))) for v,i in zip(UP,imgs) if i in UPs)
    print("T",n,"images in Up:",inU,"in Down:",inD,"colour-opposite among those in Up:",colopp, " fixes Up pointwise:", imgs==UP)
# the tower's two fours: TF = nodes 2,3,4,5 mirrors ; its cube is -1 on span of nodes 2..5; on Up?
def TF(v):
    for i in (1,2,3,4): v=mirror(i,v)
    return v
imgs=[TF(v) for v in UP]; print("TF on Up: in Up:",sum(i in UPs for i in imgs))
print("== full maps of the 4 colour-opposite D5 elements (kind -> kind, charges of v and Pv)")
for perm in itertools.permutations(range(5)):
    for F in itertools.product([1,-1],repeat=5):
        if F.count(-1)%2: continue
        g=lambda xv: tuple(F[i]*xv[perm[i]] for i in range(5))
        if all(all(a+b==0 for a,b in zip(colour(xx),colour(g(xx)))) for xx in XS):
            m=sorted({(NAME[UP[XI[xx]]],NAME[UP[XI[g(xx)]]]) for xx in XS})
            print(perm,[i for i in range(5) if F[i]==-1],m)
