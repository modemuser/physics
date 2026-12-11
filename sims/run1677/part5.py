import numpy as np, json, time
exec(open('<local-path>').read().split("res={}")[0])
res={}
idx=[(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]
def omega_of(k): a,b,c=np.array(k)/2; return float(np.arccos(np.cos(a)*np.cos(b)*np.cos(c)))
# dispersion anisotropy: omega/(|k|/2) -1 at |k| along directions
for name,d in [('001',(0,0,1)),('110',(1,1,0)),('111',(1,1,1))]:
    d=np.array(d,float)/np.linalg.norm(d)
    r={}
    for kk in (0.1,0.2,0.4,0.8):
        r[kk]=omega_of(kk*d)/(kk/2)-1
    # phase and group velocity numerically at kk=0.4
    kk=0.4; h=1e-5
    vg=(omega_of((kk+h)*d)-omega_of((kk-h)*d))/(2*h)
    res['disp_'+name]={'omega/(k/2)-1':r,'vg(k=0.4)':vg,'vp':omega_of(kk*d)/kk}
    print(name,r,'vg',vg)
# analytic: omega^2 = k^2/4 [1 - ...]: expansion coefficient
import sympy as sp
t,a,b,c=sp.symbols('t a b c',positive=True)
Fe=sp.cos(t*a)*sp.cos(t*b)*sp.cos(t*c)
y=sp.series(1-Fe,t,0,5).removeO(); om2=sp.expand(2*y+y**2/3); om2=sum(om2.coeff(t,n)*t**n for n in range(0,5))
res['omega2_series_a_b_c(half k)']=str(sp.factor(sp.simplify(om2)))
print('omega^2 =',sp.simplify(om2))
# real-space leapfrog packets
Lu=96  # in u = 2x units
def run(khat,T=40,sigma=5.0,kmag=0.5):
    khat=np.array(khat,float); khat/=np.linalg.norm(khat)
    g=np.indices((Lu,)*3).astype(float)/2.0   # x coords
    cen=12.0
    X=[g[a]-cen for a in range(3)]
    # periodic gaussian envelope (box 48 in x)
    L=Lu/2.0
    def per(x): return (x+L/2)%L-L/2
    env=np.exp(-sum(per(X[a])**2 for a in range(3))/(2*sigma**2))
    # transverse basis
    tmp=np.array([1,0,0.]) if abs(khat[0])<0.9 else np.array([0,1,0.])
    e1=np.cross(khat,tmp); e1/=np.linalg.norm(e1); e2=np.cross(khat,e1)
    pol={'plus':np.outer(e1,e1)-np.outer(e2,e2),'cross':np.outer(e1,e2)+np.outer(e2,e1)}
    kv=kmag*khat; om=omega_of(kv)
    ph=sum(kv[a]*X[a] for a in range(3))
    hh=1e-5; vgk=(omega_of(kv*(1+hh/kmag))-omega_of(kv*(1-hh/kmag)))/(2*hh)
    envm=np.exp(-sum(per(X[a]+vgk*khat[a])**2 for a in range(3))/(2*sigma**2))
    out={}
    # spectral TT projection of the initial data
    kk=2*np.pi*np.array(np.meshgrid(*(np.fft.fftfreq(Lu,d=0.5),)*3,indexing='ij'))  # wavevector in x units, shape (3,Lu,Lu,Lu)
    k2=np.sum(kk**2,0); k2[0,0,0]=1; kh=kk/np.sqrt(k2)
    Pt=np.eye(3)[:,:,None,None,None]-kh[:,None]*kh[None,:]
    def TTproj(Hf):   # Hf shape (3,3,...)
        Pn=np.einsum('ac...,cd...->ad...',Pt,Hf)  # P H
        PHP=np.einsum('ad...,bd...->ab...',Pn,Pt)
        tr=np.einsum('ab...,ab...->...',Pt,Hf) # P:H
        return PHP-0.5*Pt*tr
    res_loc={}
    for pn,eps in pol.items():
        h0=np.zeros((3,3)+(Lu,)*3); hm=np.zeros_like(h0)
        for a in range(3):
            for b in range(3):
                h0[a,b]=eps[a,b]*env*np.cos(ph)
                hm[a,b]=eps[a,b]*envm*np.cos(ph+om)   # one tick earlier (envelope drift neglected)
        # project both to TT
        H0=TTproj(np.fft.fftn(h0,axes=(2,3,4))); Hm=TTproj(np.fft.fftn(hm,axes=(2,3,4)))
        h0=np.fft.ifftn(H0,axes=(2,3,4)).real; hm=np.fft.ifftn(Hm,axes=(2,3,4)).real
        h1=hm.copy()
        hp,hc=hm,h0
        def lap(f):
            acc=-8*f*0.0
            tot=np.zeros_like(f)
            for e in eps_u:
                tot+=np.roll(f,shift=tuple(e),axis=(2,3,4))+np.roll(f,shift=tuple(-e),axis=(2,3,4))
            return 0.25*(tot-8*f)   # (1/4) sum_i [f(x+s_i)+f(x-s_i)-2f]  (4 links, 8 neighbours)
        eps_u=[np.array(e,int) for e in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
        prev,cur=hm,h0
        c0=None
        def centroid(h):
            w=np.sum(h**2,axis=(0,1))
            # smooth by 2x2x2 block average to find a reference (peak of the envelope)
            from scipy.ndimage import uniform_filter
            ws=uniform_filter(w,size=9,mode='wrap')
            ii=np.unravel_index(np.argmax(ws),w.shape); ref=np.array(ii)/2.0
            idxs=np.indices((Lu,)*3)/2.0
            r=[per(idxs[a]-ref[a]) for a in range(3)]
            return ref+np.array([np.sum(w*r[a])/np.sum(w) for a in range(3)])
        cen0=centroid(cur)
        for step in range(T):
            nxt=2*cur-prev+lap(cur); prev,cur=cur,nxt
        cenT=centroid(cur)
        # TT content at the end
        HT=np.fft.fftn(cur,axes=(2,3,4)); TTc=TTproj(HT)
        msk=(k2>0.01); tot=np.sum(np.abs(HT)**2); leak=np.sum((np.abs(HT-TTc)**2)*msk)/tot
        # energy growth check
        res_loc[pn]={'centroid_shift':(cenT-cen0).tolist(),'speed_along_k':float(np.dot(cenT-cen0,khat))/T,'speed_perp':float(np.linalg.norm((cenT-cen0)-np.dot(cenT-cen0,khat)*khat))/T,'non_TT_fraction_end':float(leak)}

        # spectral evolution of the same data with the lattice omega(k) and with the continuum omega=|k|/2
        F0=np.fft.fftn(h0,axes=(2,3,4)); Fm=np.fft.fftn(hm,axes=(2,3,4))
        kx,ky,kz=kk
        omL=np.arccos(np.clip(np.cos(kx/2)*np.cos(ky/2)*np.cos(kz/2),-1,1)); omC=0.5*np.sqrt(k2)
        def spec(om):
            om=np.where(om<1e-12,1e-12,om)
            FT=(F0*np.sin(om*(T+1))-Fm*np.sin(om*T))/np.sin(om)
            return np.fft.ifftn(FT,axes=(2,3,4)).real
        for nm,om in (('lattice_spectral',omL),('continuum_spectral',omC)):
            hT=spec(om); cT=centroid(hT)
            res_loc[pn][nm+'_speed_along_k']=float(np.dot(cT-cen0,khat))/T
        res_loc[pn]['realspace_minus_lattice_spectral']=res_loc[pn]['speed_along_k']-res_loc[pn]['lattice_spectral_speed_along_k']
        print(khat,pn,res_loc[pn])
    return res_loc
for name,kh in [('001',(0,0,1)),('110',(1,1,0)),('111',(1,1,1))]:
    t0=time.time(); res['packet_'+name]=run(kh); print('time',time.time()-t0)
    json.dump(res,open('<local-path>','w'),indent=1,default=str)
