"""Run 1325: phase round the wall between the slits (Aharonov-Bohm gap). Reuses run 1314's packet and tick."""
import sys, json, numpy as np
sys.path.insert(0,"sims/run1314")
import run as R
NX,NY,XW,XS,Y0,SEP,HW,D=R.NX,R.NY,R.XW,R.XS,R.Y0,R.SEP,R.HW,R.D
A_,B_=Y0-SEP,Y0+SEP

def chi_random(seed=7): return np.random.RandomState(seed).uniform(0,2*np.pi,(NX,NY))
def phases(kind,Phi,seed=7):
    """return PH[d] (NX,NY) phase of the hop from place (x,y) in direction d, and H[y] for the hand-on at the wall."""
    PH=np.zeros((4,NX,NY)); H=np.zeros(NY)
    if kind=="flux" or kind=="relabel":
        # vertical hop (0,+1) is d=1; (0,-1) is d=3. Crossing between rows Y0 and Y0+1, columns XW+1..XS.
        PH[1,XW+1:XS+1,Y0]=Phi; PH[3,XW+1:XS+1,Y0+1]=-Phi
        # the torus needs total flux nothing: a second string, opposite, between rows Y0+128 and Y0+129 (the wall is closed there)
        PH[1,XW+1:XS+1,(Y0+128)%NY]=-Phi; PH[3,XW+1:XS+1,(Y0+129)%NY]=Phi
        if kind=="relabel": H[Y0+1:]=Phi; H[0]=Phi    # = chi = Phi on x>XW, Y0<y<=Y0+128
    if kind=="random":
        chi=np.random.RandomState(seed).uniform(0,2*np.pi,(NX,NY))
        for d,(dx,dy) in enumerate(D):
            PH[d]=np.roll(np.roll(chi,(-dx,-dy),axis=(0,1)),0,axis=0)-chi
        # chi(to)-chi(from) with to=(x+dx,y+dy)
        H=chi[XW+1,:]-chi[XW,:]
    return PH,H

def loop_sum(PH,H):
    """sum of link phases round: hand-on at A, up column XW+1 from A to B, hand-on back at B, down column XW (nothing)."""
    s=PH[0,XW-1,A_]+H[A_]
    for y in range(A_,B_): s+=PH[1,XW+1,y]
    s-=H[B_]+PH[0,XW-1,B_]
    for y in range(B_,A_,-1): s+=PH[3,XW-1,y]
    return float((s+np.pi)%(2*np.pi)-np.pi)

def run(th,PH,H,slits,k0=1.0,T=330,chi=None):
    tick=R.step_factory(th); a,vel=R.packet(k0,th)
    if chi is not None: a=a*np.exp(1j*chi)[None]
    c=2*np.cos(th)/4; e=np.exp(1j*th); EP=np.exp(1j*PH)
    open_rows=np.zeros(NY,bool)
    for cc in slits: open_rows[cc-HW:cc+HW+1]=True
    EH=np.exp(1j*H)
    tally=np.zeros(NY)
    for t in range(T):
        s=a.sum(axis=0); S=c*s[None]-e*a
        b=np.zeros_like(a)
        for d,(dx,dy) in enumerate(D):
            b[(d+2)%4]=np.roll(np.roll(S[d]*EP[d],dx,axis=0),dy,axis=1)
        a=b
        arr=a[2,XW,:].copy(); arr[~open_rows]=0; arr=arr*EH
        a[:,XW,:]=0; a[2,XW+1,:]+=arr
        a[:,0,:]=0
        tally+=(abs(a[:,XS,:])**2).sum(axis=0); a[:,XS,:]=0
    return tally

def peaks(I,rows):
    out=[]
    for r in rows[1:-1]:
        if I[r]>I[r-1] and I[r]>=I[r+1]:
            y0,y1,y2=I[r-1],I[r],I[r+1]; out.append(r+0.5*(y0-y2)/(y0-2*y1+y2))
    return np.array(out)

if __name__=="__main__":
    rows=np.arange(Y0-40,Y0+41); res={}
    Phis=[0,np.pi/4,np.pi/2,2*np.pi/3,np.pi,3*np.pi/2,2*np.pi]
    for th,name in [(0.0,"field"),(0.3,"body")]:
        r={}
        PH0,H0=phases("flux",0.0)
        I0=run(th,PH0,H0,[A_,B_]); pk0=peaks(I0,rows); sp=float(np.diff(pk0).mean())
        r["spacing_rows"]=sp; r["peaks_phi0"]=pk0.tolist(); peak=float(I0.max())
        Ipi=run(th,*phases("flux",np.pi),[A_,B_]); Ih=run(th,*phases("flux",np.pi/2),[A_,B_])
        Ia=run(th,PH0,H0,[A_]); Ib=run(th,PH0,H0,[B_])
        ReX2=(I0-Ipi)/4              # 2Re X = (I0-Ipi)/2... see below
        # I_Phi = Ia+Ib+2Re(e^{-i Phi}X) = Ia+Ib+cos(Phi) 2ReX - sin(Phi) 2ImX ... use I0,Ipi,Ih
        U=(I0-Ipi)/2                  # 2 Re X
        Vv=(Ih-(I0+Ipi)/2)            # I(pi/2)-(Ia+Ib) = -sin... : 2Re(e^{-i pi/2}X)=2 Im X
        flux={}
        for Phi in Phis:
            PH,H=phases("flux",Phi); I=run(th,PH,H,[A_,B_])
            pred=(I0+Ipi)/2+np.cos(Phi)*U+np.sin(Phi)*Vv
            pk=peaks(I,rows)
            # shift of the peaks: match each peak to the nearest phi=0 peak, signed shift mod spacing
            sh=[(p-pk0[np.argmin(abs(pk0-p))]) for p in pk]; sh=[x-sp*np.round(x/sp) for x in sh]
            sh=float(np.median(sh))
            flux[f"{Phi:.4f}"]={"Phi_over_2pi":Phi/(2*np.pi),"loop_sum":loop_sum(*phases("flux",Phi)),
              "max|I-pred|/peak":float(abs(I-pred).max()/peak),"max|I-I0|/peak":float(abs(I-I0).max()/peak),
              "peaks":pk.tolist(),"peak_shift_rows":sh,"shift_over_spacing":sh/sp,
              "contrast":R.contrast(I,rows)}
        r["flux"]=flux
        rel={}
        for kind in ("relabel","random"):
            for Phi in ([np.pi/2,np.pi,3*np.pi/2] if kind=="relabel" else [0.0]):
                PH,H=phases(kind,Phi); I=run(th,PH,H,[A_,B_],chi=chi_random() if kind=='random' else None)
                rel[f"{kind}_{Phi:.4f}"]={"loop_sum":loop_sum(PH,H),"max|I-I0|/peak":float(abs(I-I0).max()/peak)}
        r["relabel"]=rel
        res[name]=r
        print(name,json.dumps(r,indent=1),flush=True)
    json.dump(res,open("sims/run1325/results.json","w"),indent=1)
