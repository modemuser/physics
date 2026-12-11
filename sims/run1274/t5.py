from common import *
import pickle
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
G=abs(S.conj()@S.T)**2
vals=sorted(set(np.round(G.flatten(),9)))
print('distinct |overlap|^2 over all 256 x 256:', len(vals), vals[:12])
K=set(c for c in range(256) if xs[c]==0)
O=[c for c in range(256) if c not in K]
ev=[c for c in O if pc(c)==0]; od=[c for c in O if pc(c)==1]
def prof(c, grp):
    return tuple(sorted(Counter(np.round(G[c,grp],9)).items()))
print('profile of an even chord vs the 112 / vs the 128:')
for c in (ev[0],ev[5],ev[50]): print(' ',prof(c,ev)[:6],'|',prof(c,od)[:6])
print('distinct profiles even->even',len(set(prof(c,ev) for c in ev)),' even->odd',len(set(prof(c,od) for c in ev)), 'odd->even',len(set(prof(c,ev) for c in od)),'odd->odd',len(set(prof(c,od) for c in od)))
print('number of chords with overlap 1 (same state) per chord:', Counter(int((G[c]>1-1e-9).sum()) for c in range(256)))
# E8
roots=[]
for i in range(8):
    for j in range(i+1,8):
        for si in (1,-1):
            for sj in (1,-1):
                v=[0]*8; v[i]=2*si; v[j]=2*sj; roots.append(v)   # doubled coordinates
for bits in range(256):
    if pc(bits)==0: roots.append([-1 if (bits>>k)&1 else 1 for k in range(8)])
R8=np.array(roots); ip=(R8@R8.T)//4
print('roots',len(roots), Counter(ip[0].tolist()), Counter(ip[112].tolist()))
D=ip[:112,:112]; Hh=ip[112:,112:]; DH=ip[:112,112:]
print('D8 root vs D8:', sorted(Counter(D[0].tolist()).items()), ' vs half:', sorted(Counter(DH[0].tolist()).items()))
print('half root vs half:', sorted(Counter(Hh[0].tolist()).items()), ' vs D8:', sorted(Counter(DH[:,0].tolist()).items()))
pickle.dump(G,open(os.path.join(HERE,'gram.pkl'),'wb'))
