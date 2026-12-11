exec(open('A3b.py').read().split("def speeds")[0])
# detail: B with (1,-1,-1)
Uf=builderB((1,-1,-1))
for dn in ('z','111','gen5'):
    rows=analyse(Uf,TmB,K,dirs[dn],''); show([o for o in rows if abs(o['v'])<5],'B (1,-1,-1) direction '+dn)
# reference (ii): Sym^2 of the 12-link walker at K/2 each (equal sharing put in)
V12,Rev12=links(S)
Tlink=np.array([np.zeros(5) for _ in range(12)])
KV=np.array([sym5(a,b).ravel() for a in V12 for b in V12])   # 144x25
idx=[(i,j) for i in range(12) for j in range(i,12)]
Bm=np.zeros((144,78))
for a,(i,j) in enumerate(idx):
    if i==j: Bm[i*12+i,a]=1
    else: Bm[i*12+j,a]=Bm[j*12+i,a]=1/np.sqrt(2)
Tsym=Bm.T@KV
def Uf2(k): 
    u=Uwalk(S,k/2); return Bm.T@np.kron(u,u)@Bm
for dn in ('z','111','110','gen5','hid h1'):
    rows=analyse(Uf2,Tsym,K,dirs[dn],'')
    nc=[o for o in rows if abs(abs(o['v'])-1)<2e-3]
    print('Sym^2(12) at K/2 each, dir',dn,': states at |v|=c:',[(round(o['v'],4),o['dim'],o['hw']) for o in nc],' frozen dim',nfrozen(rows))
    # other speeds
    print('      other moving speeds',sorted(set(round(abs(o['v']),3) for o in rows if 1e-3<abs(o['v'])<5 and abs(abs(o['v'])-1)>2e-3)))
