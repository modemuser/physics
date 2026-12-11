import json, numpy as np, itertools
res=json.load(open('results_t1_raw.json'))
els=set()
for a,b,c in itertools.product(range(4),repeat=3): els.add(((2*a+2*b)%4,(2*a+2*c)%4,(2*b+2*c)%4))
def cls(m): return min(tuple((m[i]+e[i])%4 for i in range(3)) for e in els)
out={}
for name,nodes in res.items():
    tot={'0':0.0,'pi':0.0}; ntot={'0':0,'pi':0}; classes={}
    for n in nodes:
        m=tuple(int(round(x))%4 for x in n['k0_over_pi']); w='0' if n['omega0']==0 else 'pi'
        q=n['charges']['0.2']['up']; q1=n['charges']['0.1']['up']
        assert abs(q-q1)<1e-6 or q!=q, (name,m,q,q1)
        norm=2.0 if name=='A_fwd_4x4' else 1.0   # A = 1 (x) W : two identical copies
        chi=q/norm
        tot[w]+=chi; ntot[w]+=1
        classes.setdefault((cls(m),w),[]).append((m,chi,n['mult'],n['flat'],n['exp_min'],n['exp_max']))
    # per class: all members equal? (FCC translations are exact symmetries)
    cl={}
    for (c,w),lst in classes.items():
        chis=set(round(x[1],3) for x in lst); cl[(c,w)]=(len(lst),sorted(chis),lst[0][2],lst[0][3])
    red={'0':sum(sorted(v[1])[0] if len(v[1])==1 else np.nan for (c,w),v in cl.items() if w=='0'),'pi':sum(sorted(v[1])[0] if len(v[1])==1 else np.nan for (c,w),v in cl.items() if w=='pi')}
    print('=====',name,' nodes on 4pi torus:',ntot,' net chi on 4pi torus:',tot,' | classes under FCC (reduced zone):',len(cl),' net chi in reduced zone:',red)
    for (c,w),v in sorted(cl.items()): print('   class k/pi=%s w=%s  members=%d chi=%s mult=%d flat=%d'%(c,w,v[0],v[1],v[2],v[3]))
    out[name]=dict(n0=ntot['0'],npi=ntot['pi'],net_torus=tot,net_reduced=red,nclass=len(cl))
json.dump(out,open('results_t1_summary.json','w'),indent=1,default=float)
