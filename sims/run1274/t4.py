from common import *
import pickle
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
def rel(c,e):   # state c vs state e (same class): 0 if equal up to global sign, 1 if (+,-,-,+)-type
    idx=np.nonzero(abs(S[c])>1e-9)[0]
    r=S[c][idx]/S[e][idx]
    ang=np.round(np.angle(r)/np.pi).astype(int)%2
    # up to global sign: compare entries
    return int(len(set(ang))>1), ang
# is it really only global signs and one-bit pattern?
bad=0
for c in range(256):
    for d in range(1,256):
        if xs[d]==0:
            r=S[c^d][np.nonzero(abs(S[c])>1e-9)[0]]/S[c][np.nonzero(abs(S[c])>1e-9)[0]]
            if not np.allclose(abs(r),1): bad+=1
print('bad',bad)
# phi(c,d) for d in K
K=[d for d in range(256) if xs[d]==0]
def phi(c,d): return rel(c^d,c)[0]
# fit: phi(c,d) as function of (c bits) x (d in K: via 4 key bits of d)
def kb(d): return [(d>>k)&1 for k in range(4)]   # K elements are determined by low nibble
table={(c,d):phi(c,d) for c in range(256) for d in K}
# depends on c only through ...?
dep=defaultdict(set)
for (c,d),v in table.items(): dep[d].add(v)
print('d with phi independent of c:', sum(1 for d,s in dep.items() if len(s)==1),'of',len(dep))
# anf degree over F2 in variables (c0..c7, d0..d3)
nv=12
f={}
for (c,d),v in table.items(): f[c|((d&15)<<8)]=v
# moebius transform
a=[f[i] for i in range(1<<nv)]
for i in range(nv):
    for m in range(1<<nv):
        if m>>i&1: a[m]^=a[m^(1<<i)]
terms=[m for m in range(1<<nv) if a[m]]
names=['c%d'%i for i in range(8)]+['d%d'%i for i in range(4)]
print('ANF terms:',[ '*'.join(names[i] for i in range(nv) if m>>i&1) or '1' for m in terms])
