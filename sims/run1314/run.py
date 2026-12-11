"""Run 1314: two slits on the four-link square net (QUA-119)."""
import numpy as np, json, itertools
D=[(1,0),(0,1),(-1,0),(0,-1)]
NX,NY=160,256
XW,XS=60,120          # wall column, screen column
SEP=8                 # slit centres at y0 +/- SEP; the 3-slit case adds a third at y0+3*... below
HW=1                  # slit half width: places c-1..c+1
Y0=NY//2

def Umat(kx,ky,th):
    c=2*np.cos(th)/4; e=np.exp(1j*th)
    S=np.full((4,4),c,complex)-e*np.eye(4)
    M=np.zeros((4,4),complex)
    for d,(dx,dy) in enumerate(D):
        M[(d+2)%4,:]+=np.exp(-1j*(kx*dx+ky*dy))*S[d,:]
    return M
def branch(kx,th,h=1e-5):
    w,v=np.linalg.eig(Umat(kx,0,th)); ph=np.angle(w)
    w2=np.angle(np.linalg.eig(Umat(kx+h,0,th))[0])
    best=None
    for i in range(4):
        j=np.argmin(abs(np.exp(1j*w2)-np.exp(1j*ph[i])))
        vel=-np.angle(np.exp(1j*(w2[j]-ph[i])))/h
        if best is None or vel>best[0]: best=(vel,v[:,i])
    return best

def packet(k0,th,xc=25,sx=12,sy=40):
    vel,vec=branch(k0,th)
    x=np.arange(NX)[:,None]; y=np.arange(NY)[None,:]
    env=np.exp(-((x-xc)**2)/(2*sx**2)-((y-Y0)**2)/(2*sy**2))*np.exp(1j*k0*x)
    a=np.zeros((4,NX,NY),complex)
    for d in range(4): a[d]=vec[d]*env
    a[:,XW:,:]=0; a[:,0,:]=0   # nothing of the start lies behind the wall (else it is a source common to every opening)
    a/=np.sqrt((abs(a)**2).sum())
    return a,vel

def step_factory(th):
    c=2*np.cos(th)/4; e=np.exp(1j*th)
    def tick(a):
        s=a.sum(axis=0)
        S=c*s[None]-e*a
        b=np.zeros_like(a)
        for d,(dx,dy) in enumerate(D):
            b[(d+2)%4]=np.roll(np.roll(S[d],dx,axis=0),dy,axis=1)
        return b
    return tick

def run(th,k0,slits,T=330,phi=None,markslit=None,power=2,oneway=False,hand=False):
    """slits: list of centre rows (absolute) that are open. phi: marker angle at markslit.
    returns screen tally per row, using |.|^power of each amount arriving (power 2 is the reading)."""
    tick=step_factory(th)
    a,vel=packet(k0,th)
    psi=np.stack([a,np.zeros_like(a)])      # marker 0/1
    open_rows=np.zeros(NY,bool)
    for c in slits: open_rows[c-HW:c+HW+1]=True
    amask=np.zeros(NY,bool)
    if markslit is not None: amask[markslit-HW:markslit+HW+1]=True
    tally=np.zeros(NY); pw=0.0
    for t in range(T):
        psi=np.stack([tick(psi[0]),tick(psi[1])])
        # wall: all but the openings are absorbing
        if hand:
            # opening = a place that hands on what arrives from the left (link 2) to column XW+1, no scatter;
            # closed places read and absorb; nothing arrives from the right (link 0 dropped).
            arr=psi[:,2,XW,:].copy(); arr[:,~open_rows]=0
            if phi is not None:
                m=amask; p0=arr[0][m].copy()
                arr[0][m]=np.cos(phi)*p0; arr[1][m]=np.sin(phi)*p0+arr[1][m]
            psi[:,:,XW,:]=0
            psi[:,2,XW+1,:]+=arr
        else:
          psi[:,:,XW,~open_rows]=0
        if oneway and not hand: psi[:,0,XW,:]=0   # link E at the wall = arrivals from the right: absorbed
        if phi is not None and not hand:
            m=amask
            p0=psi[0][:,XW,m].copy()
            psi[0][:,XW,m]=np.cos(phi)*p0
            psi[1][:,XW,m]=np.sin(phi)*p0+psi[1][:,XW,m]
        # left edge absorbs
        psi[:,:,0,:]=0
        # screen reads and removes
        sc=(abs(psi[:,:,XS,:])**power).sum(axis=(0,1))
        tally+=sc
        psi[:,:,XS,:]=0
    return tally,vel,float((abs(psi)**2).sum())

def contrast(I,rows):
    s=I[rows]; return (s.max()-s.min())/(s.max()+s.min())

if __name__=="__main__":
    out={}
    for ow in (True,):
     for th,name in [(0.0,"field"),(0.3,"body")]:
        k0=1.0
        A=Y0-SEP; B=Y0+SEP; C=Y0+3*SEP
        # for the Sorkin check three slits sit at Y0-SEP, Y0+SEP, Y0 (centre) -> spacing uneven on purpose
        Cc=Y0
        Ia,vel,_=run(th,k0,[A],oneway=ow,hand=True); Ib,_,_=run(th,k0,[B],oneway=ow,hand=True); Iab,_,_=run(th,k0,[A,B],oneway=ow,hand=True)
        rows=np.arange(Y0-40,Y0+41)
        tot=Iab[rows].sum()
        res={"vel":float(vel),"I_ab_total_peak":float(Iab.max()),
             "contrast_AB":float(contrast(Iab,rows)),
             "contrast_A":float(contrast(Ia,rows)),"contrast_B":float(contrast(Ib,rows)),
             "incoherent_sum_contrast":float(contrast(Ia+Ib,rows)),
             "max|Iab-Ia-Ib|/peak":float(abs(Iab-Ia-Ib).max()/Iab.max())}
        # fringe spacing: peaks of Iab
        pk=[int(r) for r in rows[1:-1] if Iab[r]>Iab[r-1] and Iab[r]>Iab[r+1]]
        res["peaks_AB"]=pk
        res["peak_spacings"]=[int(b-a) for a,b in zip(pk,pk[1:])]
        # Sorkin: three openings, all subsets, for power 2 and for power 4 and 3
        sub={}
        for pw in (2,3,4):
            I={}
            for r in range(1,4):
                for S in itertools.combinations([A,B,Cc],r):
                    I[S],_,_=run(th,k0,list(S),power=pw,oneway=ow,hand=True)
            Ia_,Ib_,Ic_=I[(A,)],I[(B,)],I[(Cc,)]
            kap=I[(A,B,Cc)]-I[(A,B)]-I[(A,Cc)]-I[(B,Cc)]+Ia_+Ib_+Ic_
            sub[f"power{pw}"]={"max|kappa|":float(abs(kap).max()),"peak_Iabc":float(I[(A,B,Cc)].max()),
                               "ratio":float(abs(kap).max()/I[(A,B,Cc)].max())}
        res["sorkin"]=sub
        # which way
        mk={}
        base=contrast(Iab,rows)
        for phi in np.linspace(0,np.pi/2,7):
            Im,_,_=run(th,k0,[A,B],phi=phi,markslit=A,oneway=ow,hand=True)
            c=contrast(Im,rows)
            # linear prediction from separate runs: I = Ia + Ib + cos(phi) * (Iab - Ia - Ib)
            pred=Ia+Ib+np.cos(phi)*(Iab-Ia-Ib)
            mk[f"{phi:.4f}"]={"cos":float(np.cos(phi)),"contrast":float(c),"ratio_to_unmarked":float(c/base),
                              "max|I-pred|/peak":float(abs(Im-pred).max()/Iab.max())}
        res["marker"]=mk
        out[name+('_hand')]=res
        print(name,ow,json.dumps({k:res[k] for k in ('contrast_AB','contrast_A','peak_spacings','sorkin')},indent=0)); print({k:(v['ratio_to_unmarked'],v['cos'],v['max|I-pred|/peak']) for k,v in res['marker'].items()})
    json.dump(out,open("sims/run1314/results.json","w"),indent=1)
