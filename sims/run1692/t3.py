from lib92 import *
np.set_printoptions(precision=6,suppress=True,linewidth=170)
res={}
Vs=tickV(lambda k:A3(k,1.0,'i'))
J,info=sector_J(Vs)
print({k:(v['dim'],v['movdim'],v['J2eig']) for k,v in info.items()})
f=lambda k: np.arccos(np.prod(np.cos(np.asarray(k))))
om=lambda k: f(np.asarray(k)/2)      # omega_s(k)=f(k/2)
th=lambda k: f(k)/2
def wrap(x): return (np.asarray(x)+np.pi)%(2*np.pi)-np.pi
def label(ph,q):
    cand={'0':0,'pi':np.pi,'wp':om(q),'wm':-om(q),'tp':th(q),'tm':-th(q),'qp':np.pi-th(q),'qm':-(np.pi-th(q))}
    best=min(cand,key=lambda n:abs(wrap(ph-cand[n]))); return best,abs(wrap(ph-cand[best]))
def single_bands(q,n):
    """phases, labels, helicity (n.J expectation at small q)"""
    qn=np.asarray(q)*np.asarray(n)
    ev,V=np.linalg.eig(Vs(qn)); ph=np.angle(ev)
    # helicity from tiny momentum along the same direction
    e2,V2=np.linalg.eig(Vs(1e-3*np.asarray(n))); ph2=np.angle(e2)
    Jn=sum(n[a]*J[a] for a in range(3))
    out={}
    for i in range(8):
        lab,err=label(ph[i],np.linalg.norm(qn)*0+1) if False else (None,None)
    return ph,V
dirs={'z':np.array([0,0,1.]),'111':np.ones(3)/np.sqrt(3),'123':np.array([1,2,3.])/np.sqrt(14)}
table={}
for dn,n in dirs.items():
  for K in (0.3,1.2):
    qv=K/2*n          # each quantum carries K/2
    ev,V=np.linalg.eig(Vs(qv)); ph=np.angle(ev)
    # helicities from small momentum eigenvectors, matched by label
    nl=n if dn!='z' else np.array([0.2,0.3,1.0])/np.linalg.norm([0.2,0.3,1.0])
    qq=1e-2; e2,V2=np.linalg.eig(Vs(qq*nl)); ph2=np.angle(e2); n_=n; n=nl
    Jn=sum(n[a]*J[a] for a in range(3))
    lab_h={}
    for i in range(8):
        # label by closed form at small q
        lab=min({'0':0,'pi':np.pi,'wp':om(qq*nl),'wm':-om(qq*nl),'tp':th(qq*nl),'tm':-th(qq*nl),'qp':np.pi-th(qq*nl),'qm':-(np.pi-th(qq*nl))}.items(),key=lambda kv:abs(wrap(ph2[i]-kv[1])))[0]
        v=V2[:,i]/np.linalg.norm(V2[:,i]); lab_h[lab]=float(np.real(v.conj()@Jn@v))
    n=n_
    # labels at K/2 with exact closed forms
    q=np.linalg.norm(qv)
    names={'0':0,'pi':np.pi,'wp':om(qv),'wm':-om(qv),'tp':th(qv),'tm':-th(qv),'qp':np.pi-th(qv),'qm':-(np.pi-th(qv))}
    chk=max(min(abs(wrap(p-names[nm])) for p in ph) for nm in names)
    Om=om(K*n)  # omega_s(K)
    rows=[]
    for a,pa in names.items():
        for b,pb in names.items():
            tot=pa+pb; h=lab_h[a]+lab_h[b]
            d={'+w':wrap(tot-Om),'-w':wrap(tot+Om),'pi+w':wrap(tot-np.pi-Om),'pi-w':wrap(tot-np.pi+Om),'0':wrap(tot),'pi':wrap(tot-np.pi)}
            kmin=min(d,key=lambda x:abs(d[x]))
            rows.append((a,b,round(h,3),kmin,float(abs(d[kmin]))))
    table[f'{dn}_K{K}']=dict(closed_form_check=float(chk),helicities={k:round(v,3) for k,v in lab_h.items()},rows=rows)
    exact=[r for r in rows if r[4]<1e-12]
    print(dn,K,'closed form band check',chk,'helicities',{k:round(v,2) for k,v in lab_h.items()})
    # states at +-omega_s, pi+-omega_s: exact vs approximate
    for tgt in ('+w','-w','pi+w','pi-w'):
        ex=[(r[0],r[1],r[2]) for r in rows if r[3]==tgt and r[4]<1e-12]
        ap=[(r[0],r[1],r[2],round(r[4],5)) for r in rows if r[3]==tgt and 1e-12<=r[4]<0.05*K]
        print('  ',tgt,'exact (ordered pairs of bands)',ex)
        print('  ',tgt,'approx (within 5% K):',ap)
res['pair_table']=table
json.dump(res,open('res3.json','w'),default=str)
