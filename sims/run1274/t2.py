from common import *
import pickle
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
def vec(c): return np.array([(c>>k)&1 for k in range(8)],dtype=np.int64)
def num(v): return int(sum(int(v[k])<<k for k in range(8)))
A = np.zeros((8,8),np.int64)
for k in range(8): A[k,(k+1)%8]=A[(k+1)%8,k]=1
IA = (np.eye(8,dtype=np.int64)+A)%2
def layer(x,z):   # Pauli (x,z) conjugated by H.D : D = S on each slot + CZ on each ring link
    return (z + IA@x)%2, x.copy()
def total(c, rounds=3):
    X=np.zeros(8,np.int64); Z=np.zeros(8,np.int64)
    for r in range(1,rounds+1):
        x,z = vec(c), np.zeros(8,np.int64)
        for _ in range(1+2*(rounds-r)): x,z = layer(x,z)
        X=(X+x)%2; Z=(Z+z)%2
    return X,Z
xs=[num(total(c)[0]) for c in range(256)]
zs=[num(total(c)[1]) for c in range(256)]
out0 = int(np.argmax(abs(S0[0])))
ok = all(int(np.argmax(abs(S0[c])))==out0^xs[c] for c in range(256))
print('x-part of tableau equals exact latch-off output (relative to chord 0):', ok, 'out0',out0)
# linear?
lin = all(xs[a^b]==xs[a]^xs[b] and zs[a^b]==zs[a]^zs[b] for a in range(256) for b in (1,2,4,8,16,32,64,128))
print('linear', lin)
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
print('rank x',rank(xs),'rank z',rank(zs),'rank (x,z)',rank([xs[c]|(zs[c]<<8) for c in range(256)]))
K=[c for c in range(256) if xs[c]==0]
K0=[c for c in range(256) if ((c>>0)&1)==((c>>4)&1) and ((c>>1)&1)==((c>>5)&1) and ((c>>2)&1)==((c>>6)&1) and ((c>>3)&1)==((c>>7)&1)]
print('ker x == the 16 chords slot k = slot k+4:', sorted(K)==sorted(K0), len(K))
print('rank z on K', rank([zs[c] for c in K]), 'rank of (x,z) kernel: chords with x=z=0:', sum(1 for c in range(256) if xs[c]==0 and zs[c]==0))
pc=lambda v:bin(v).count('1')&1
q=[pc(xs[c]&zs[c]) for c in range(256)]
par=[pc(c) for c in range(256)]
print('q=x.z ones on 256:', sum(q))
omega=lambda a,b: pc(xs[a]&zs[b])^pc(zs[a]&xs[b])
Wr=rank([sum(omega(a,1<<k)<<k for k in range(8)) for a in range(256)])
print('rank of box commutation form on chords', Wr)
O=[c for c in range(256) if c not in K]  # 240
ev=[c for c in O if par[c]==0]; od=[c for c in O if par[c]==1]
print('240:', len(O), 'even', len(ev), 'odd', len(od))
print('q on even(112) / odd(128):', Counter(q[c] for c in ev), Counter(q[c] for c in od), ' q on K', Counter(q[c] for c in K), 'ones among 240:', sum(q[c] for c in O))
# q from a different natural choice: bilinear polarisation of q : b(a,b)=q(a^b)+q(a)+q(b)
b=lambda a,c: q[a^c]^q[a]^q[c]
print('q quadratic (polarisation = box commutation form):', all(b(a,c)==omega(a,c) for a in range(0,256,5) for c in range(256)))
# parity vs q, x, z : is parity a function of the x,z images?
fx={}
print('parity function of x? ',all(len({par[c] for c in range(256) if xs[c]==v})==1 for v in set(xs)))
print('parity linear in z? check parity as linear function of (x,z): ')
# solve parity(c)= u.x(c)+w.z(c)
import itertools
sol=[(u,w) for u in range(256) for w in range(256) if all(par[c]==(pc(u&xs[c])^pc(w&zs[c])) for c in (1,2,4,8,16,32,64,128))]
print('  number of (u,w) giving parity as a linear function of (x,z):', len(sol))
pickle.dump((xs,zs),open(os.path.join(HERE,'tab.pkl'),'wb'))
