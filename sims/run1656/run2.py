import sys, json, time
sys.path.insert(0,'<local-path>')
from lib56 import *
from scipy.linalg import schur
np.set_printoptions(precision=5,suppress=True,linewidth=170)
N=128; Ltot=float(N); dk=2*np.pi/N
phi,_=sector_basis(); phi=phi.real
def gradtheta(k):
    k=np.asarray(k,float); P=np.prod(np.cos(k)); th=0.5*np.arccos(P)
    return 0.5*P*np.tan(k)/np.sqrt(1-P*P)
def hess_theta(k,h=1e-4):
    H=np.zeros((3,3))
    for a in range(3):
        e=np.zeros(3);e[a]=h; H[:,a]=(gradtheta(k+e)-gradtheta(k-e))/(2*h)
    return H
def mode_data(ms):
    """for each integer mode vector m: k, eigen phases and vectors of the bands qp,qm,pi,  triplet projector, T"""
    out=[]
    for m in ms:
        k=dk*np.asarray(m,float)
        U=Vst(k); Tt,Z=schur(U,output='complex'); ev=np.diag(Tt); ph=np.angle(ev); th=theta(k)
        tgt=[np.pi,np.pi-th,-(np.pi-th)]  # pi, qp, qm
        idx=[]
        for t in tgt:
            d=np.abs(np.exp(1j*ph)-np.exp(1j*t)); d[idx]=9; idx.append(int(np.argmin(d)))
        V3=Z[:,idx]   # columns pi, qp, qm
        X=V3@(V3.conj().T@phi); u,s,vh=np.linalg.svd(X,full_matrices=False); T=u@vh
        out.append((k,ev,Z,idx,V3,T))
    return out
def run_config(name,m0,pol,lam_note="",sx=10.0,nt=(0,60,120,180,240),forward=True,launch='dressed',ehat=None):
    t0=time.time()
    k0=dk*np.array(m0,float); k0n=k0/np.linalg.norm(k0)
    spread=int(np.ceil(4.0/(sx*dk)))
    rng_=range(-spread,spread+1)
    ms=[(m0[0]+i,m0[1]+j,m0[2]+l) for i in rng_ for j in rng_ for l in rng_ if (dk**2*(i*i+j*j+l*l))<=(4.0/sx)**2]
    ms_m=[(-a,-b,-c) for (a,b,c) in ms]       # the -k0 lobe
    ms_all=ms+ms_m
    D=mode_data(ms_all); M=len(ms)
    # polarisation vector
    if ehat is None:
        e=np.zeros(3); e[2]=1.0  # z axis default
        ehat=e
    # amplitudes
    amp=np.array([np.exp(-sx**2*np.sum((dk*np.array(m)-k0)**2)) for m in ms])
    # build F(k) at lobe +k0 and lobe -k0 for a real forward wave: F(x)= g(x)(e + i s k0n x e) cos(k0.x)
    def build(sgn):
        F=[]
        for (m,d) in zip(ms_all,D):
            k=d[0]; lobe=+1 if len(F)<M else -1
            kk=lobe*k   # a(k-k0) lobe: amplitude Gaussian around lobe*k0
            a=np.exp(-sx**2*np.sum((k-lobe*k0)**2))*0.5
            e1=ehat-(ehat@k0n)*k0n; e1/=np.linalg.norm(e1); e2=np.cross(k0n,e1)
            if pol=='linear': f=(e1+1j*sgn*e2)*a
            elif pol=='circ+': f=(e1+1j*sgn*e2)*a*(1 if lobe==1 else 0)*2   # only the +k lobe: single band
            elif pol=='circ-': f=(e1-1j*sgn*e2)*a*(1 if lobe==1 else 0)*2
            F.append(f.astype(complex))
        return F
    res=None
    best=None
    for sgn in (1,-1):
        F=build(sgn); psi=[]; leakforward=0; tot=0
        for f,d in zip(F,D):
            k,ev,Z,idx,V3,T=d
            n=T.conj().T@V3[:,0]; n=np.real(n*np.exp(-1j*np.angle(n[np.argmax(abs(n))])))
            n/=np.linalg.norm(n)
            if launch=='dressed': f=f-(f@n)*n if False else f-n*(n@f)
            p=T@f if launch=='dressed' else phi@f
            psi.append(p)
        # weight in forward-moving bands: qp at +lobe, qm at -lobe
        wf=0;wt=0
        for i,(p,d) in enumerate(zip(psi,D)):
            k,ev,Z,idx,V3,T=d
            c=Z.conj().T@p; wt+=np.linalg.norm(p)**2
            wf+=abs(c[idx[1]])**2 if i<M else abs(c[idx[2]])**2
        if best is None or wf/wt>best[0]: best=(wf/wt,sgn,psi)
    fw,sgn,psi=best
    # evolve exactly in eigenbasis and check against tick iteration for a few ticks
    def evolve(p,d,t):
        k,ev,Z,idx,V3,T=d; c=Z.conj().T@p; return Z@(np.exp(1j*np.angle(ev)*t)*c)
    chk=0
    for i in range(0,len(psi),max(1,len(psi)//40)):
        d=D[i]; q=psi[i].copy()
        for _ in range(240): q=Vst(d[0])@q
        chk=max(chk,abs(q-evolve(psi[i],d,240)).max())
    # leakage out of the triplet bundle (exact eigenpacket: 0)
    def leak(t):
        num=0;den=0
        for p,d in zip(psi,D):
            k,ev,Z,idx,V3,T=d; q=evolve(p,d,t); pt=V3@(V3.conj().T@q); num+=np.linalg.norm(q-pt)**2; den+=np.linalg.norm(q)**2
        return num/den
    # predicted group velocity: weights |psi|^2 on forward band
    vg_pred=np.zeros(3); w_=0
    for i,(p,d) in enumerate(zip(psi,D)):
        k,ev,Z,idx,V3,T=d; c=Z.conj().T@p
        wq=abs(c[idx[1]])**2 if i<M else abs(c[idx[2]])**2   # forward bands: qp at +lobe, qm at -lobe
        wb=abs(c[idx[2]])**2 if i<M else abs(c[idx[1]])**2
        vg_pred+=wq*gradtheta(k if i<M else -k)*(1 if i<M else 1)+wb*(-gradtheta(k if i<M else -k)); w_+=wq+wb
    # careful sign: qp(k) moves along +grad theta(k); qm(k) moves along -grad theta(k). lobe +: k near k0; lobe -: k near -k0, grad theta(-k)= -grad theta(k)
    vg_pred=np.zeros(3);w_=0
    for i,(p,d) in enumerate(zip(psi,D)):
        k,ev,Z,idx,V3,T=d; c=Z.conj().T@p
        g=gradtheta(k)
        vg_pred+=abs(c[idx[1]])**2*g - abs(c[idx[2]])**2*g; w_+=abs(c[idx[1]])**2+abs(c[idx[2]])**2+abs(c[idx[0]])**2
    vg_pred/=w_
    H=hess_theta(k0)
    # snapshots
    stats=[]
    kidx=np.array([[(m[a])%N for a in range(3)] for m in ms_all])
    def fieldfun(coefs3,sign_comp=None):
        out=np.zeros((N,N,N),complex); out[kidx[:,0],kidx[:,1],kidx[:,2]]=coefs3
        return np.fft.ifftn(out)*N**3
    def circmean(rho):
        mu=[]
        for a in range(3):
            marg=rho.sum(axis=tuple(b for b in range(3) if b!=a))
            z=np.sum(marg*np.exp(2j*np.pi*np.arange(N)/N)); mu.append((np.angle(z)/(2*np.pi)*N))
        return np.array(mu)
    prev=None; unwrapped=[]
    x0c=None
    for t in nt:
        P=[evolve(p,d,t) for p,d in zip(psi,D)]
        Pa=np.array(P)                                 # M2 x 8
        rho=np.zeros((N,N,N))
        for c in range(8): rho+=np.abs(fieldfun(Pa[:,c]))**2
        mu=circmean(rho)
        if prev is None: unw=mu.copy()
        else:
            d_=mu-prev; d_-=N*np.round(d_/N); unw=unwrapped[-1]+d_
        prev=mu; unwrapped.append(unw)
        # recentre and moments
        sh=[int(round(N/2-mu[a])) for a in range(3)]
        rr=np.roll(rho,sh,axis=(0,1,2)); X=np.indices((N,N,N)).astype(float)-N/2
        tot=rr.sum(); cen=np.array([(rr*X[a]).sum()/tot for a in range(3)])
        C=np.array([[ (rr*(X[a]-cen[a])*(X[b]-cen[b])).sum()/tot for b in range(3)] for a in range(3)])
        # fields: dressed F=T^dag psi, local F_w=phi^T psi
        Fd=np.array([d_[5].conj().T@p for d_,p in zip(D,P)]); Fw=np.array([phi.T@p for p in P])
        res_t={}
        for nmF,FF in (('dressed',Fd),('local',Fw)):
            comp=[np.roll(fieldfun(FF[:,a]),sh,axis=(0,1,2)) for a in range(3)]
            Fx=np.stack(comp,axis=-1); E=Fx.real; B=Fx.imag
            I=np.sum(np.abs(Fx)**2,axis=-1); mask=I>0.05*I.max()
            Eb=E[mask];Bb=B[mask]
            eb=np.sum(Eb*Bb,axis=1)/(np.linalg.norm(Eb,axis=1)*np.linalg.norm(Bb,axis=1)+1e-300)
            ratio=np.linalg.norm(Eb,axis=1)/(np.linalg.norm(Bb,axis=1)+1e-300)
            # polarisation matrix of E (global)
            QE=np.einsum('xyzi,xyzj->ij',E,E)
            e1=ehat-(ehat@k0n)*k0n; e1/=np.linalg.norm(e1); e2=np.cross(k0n,e1)
            q11=e1@QE@e1;q22=e2@QE@e2;q12=e1@QE@e2
            ang=0.5*np.arctan2(2*q12,q11-q22)
            ev_=np.sort(np.linalg.eigvalsh(np.array([[q11,q12],[q12,q22]])))
            res_t[nmF]={'median|E.B|/(|E||B|)':float(np.median(np.abs(eb))),'max':float(np.abs(eb).max()),'median |E|/|B|':float(np.median(ratio)),'pol_minor/major':float(ev_[0]/ev_[1]),'pol_angle_rad':float(ang),
                        'E.k0 frac':float(np.sum((E@k0n)**2)/np.sum(E**2)),'B.k0 frac':float(np.sum((B@k0n)**2)/np.sum(B**2))}
            if nmF=='dressed':
                # transversality with respect to the exact static direction in k-space: static component weight
                pass
        stat_w=0;tw=0
        for p,d in zip(P,D):
            c=d[2].conj().T@p; stat_w+=abs(c[d[3][0]])**2; tw+=np.linalg.norm(p)**2
        stats.append({'t':t,'centroid':unw.tolist(),'cov_eigs':np.sort(np.linalg.eigvalsh(C)).tolist(),'cov_diag':np.diag(C).tolist(),'fields':res_t,'leak_out_of_triplet':leak(t),'static_weight':stat_w/tw})
        del rho,rr
    # velocity from centroid
    ts=np.array([s['t'] for s in stats],float); cs=np.array([s['centroid'] for s in stats])
    vmeas=np.array([np.polyfit(ts,cs[:,a],1)[0] for a in range(3)])
    # predicted covariance at t
    sig0=np.array(stats[0]['cov_diag'])
    pred=[]
    C0=np.array(stats[0]['cov_eigs'])
    Cx0=sx**2*np.eye(3)
    for t in nt: pred.append(np.sort(np.linalg.eigvalsh(sx**2*np.eye(3)+t**2*(H@H)/(4*sx**2))).tolist())
    out={'name':name,'m0':m0,'k0':k0.tolist(),'|k0|':float(np.linalg.norm(k0)),'wavelength':float(2*np.pi/np.linalg.norm(k0)),'pol':pol,'sx':sx,'modes':len(ms_all),'launch':launch,
         'weight_in_forward_bands_at_launch':fw,'hand_sign_used':sgn,'tick_vs_eigen_check_240ticks':chk,
         'v_meas':vmeas.tolist(),'v_pred_avg_grad_theta':vg_pred.tolist(),'v_pred_at_k0':gradtheta(k0).tolist(),'speed_meas':float(np.linalg.norm(vmeas)),'speed_pred':float(np.linalg.norm(vg_pred)),
         'speed_rel_err':float((np.linalg.norm(vmeas)-np.linalg.norm(vg_pred))/np.linalg.norm(vg_pred)),'speed_over_c':float(np.linalg.norm(vmeas)/0.5),
         'dir_angle_meas_vs_k0_rad':float(np.arccos(min(1,vmeas@k0n/np.linalg.norm(vmeas)))),'cov_pred_eigs':pred,'snapshots':stats,'seconds':time.time()-t0}
    return out
if __name__=='__main__':
    which=sys.argv[1]
    cfgs={'t111c':dict(name='(111) lam~12 circular',m0=(6,6,6),pol='circ+',ehat=np.array([1.,0,0])),
          't111l':dict(name='(111) lam~12 linear (x projected)',m0=(6,6,6),pol='linear',ehat=np.array([1.,0,0])),
          't110c':dict(name='(110) lam~12.9 circular',m0=(7,7,0),pol='circ+',ehat=np.array([0,0,1.])),
          't110l':dict(name='(110) lam~12.9 linear along z',m0=(7,7,0),pol='linear',ehat=np.array([0,0,1.])),
          't100l':dict(name='(100) lam~12.8 linear along y',m0=(10,0,0),pol='linear',ehat=np.array([0,1.,0])),
          't111l8':dict(name='(111) lam~8.2 linear',m0=(9,9,9),pol='linear',ehat=np.array([1.,0,0])),
          't111l16':dict(name='(111) lam~14.8 linear',m0=(5,5,5),pol='linear',ehat=np.array([1.,0,0])),
          't111naive':dict(name='(111) lam~12 linear, naive launch (E on Walsh comps only)',m0=(6,6,6),pol='linear',ehat=np.array([1.,0,0]),launch='naive'),
          't110naive':dict(name='(110) lam~12.9 linear z, naive launch',m0=(7,7,0),pol='linear',ehat=np.array([0,0,1.]),launch='naive'),
          }
    r=run_config(**cfgs[which])
    json.dump(r,open('<local-path>'%which,'w'),indent=1,default=float)
    print(which,{k:r[k] for k in ('name','|k0|','wavelength','weight_in_forward_bands_at_launch','tick_vs_eigen_check_240ticks','v_meas','v_pred_avg_grad_theta','speed_over_c','speed_rel_err','dir_angle_meas_vs_k0_rad','seconds')})
    for s in r['snapshots']: print(' t',s['t'],'leak',s['leak_out_of_triplet'],'static',s['static_weight'],'cov',np.round(s['cov_eigs'],2),'pred',np.round(r['cov_pred_eigs'][r['snapshots'].index(s)],2)); print('    dressed',{k:round(v,5) for k,v in s['fields']['dressed'].items()}); print('    local  ',{k:round(v,5) for k,v in s['fields']['local'].items()})
