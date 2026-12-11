# B1: does the composite h = A B obey a wave equation of its own? (a) the net's one-tick scalar law cos w = prod cos(K_a/2)
# (lattice operator residual, exact in K space), (b) evolution of h(0) as an independent field with w_s(K), (c) control: one quantum against its own 2-tick law
import os,sys,json
sys.argv=[sys.argv[0]]+sys.argv[1:]
from A2 import *
HERE=os.path.dirname(os.path.abspath(__file__))
KG=np.fft.fftfreq(L,1.0/L)*dk      # grid wavevectors in FFT order
KX,KY,KZ=np.meshgrid(KG,KG,KG,indexing='ij')
OMS=np.arccos(np.cos(KX/2)*np.cos(KY/2)*np.cos(KZ/2))
SYM_QUARTER=2*(np.cos(KX/2)*np.cos(KY/2)*np.cos(KZ/2)-1)      # (1/4) sum_i (2cos(K.s_i)-2): checked below
# check identity with the four tetrahedral links s_i=eps_i/2
S4=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
chk=np.abs(sum((2*np.cos((KX*s[0]+KY*s[1]+KZ*s[2])/2)-2) for s in S4)/4-SYM_QUARTER).max()
def hhat(modesA,modesB,t):
    Af=field(modesA,t,np.zeros(3)); Bf=field(modesB,t,np.zeros(3))
    h=np.einsum('a...,b...->ab...',Af,Bf); hs=(h+h.transpose(1,0,2,3,4))/2
    return np.array([[np.fft.fftn(hs[a,b]) for b in range(3)] for a in range(3)]),Af,Bf
def fn(x): return np.sqrt((abs(x)**2).sum())
def runB(name,m1,m2):
    A=packet_modes(m1); B=packet_modes(m2)
    h0,_,_=hhat(A,B,0)
    rows=[]
    for t in (0,40,100,200,400):
        hm,Af,_=hhat(A,B,t-1); h0t,_,_=hhat(A,B,t); hp,_,_=hhat(A,B,t+1)
        lhs=hp+hm-2*h0t; rhs=SYM_QUARTER*h0t
        eop=fn(lhs-rhs)/fn(lhs)
        hid=h0*np.exp(1j*OMS*t)
        eid=fn(h0t-hid)/fn(h0t)
        # sum of the two factors' frequencies vs w_s weighted by |h^(K)|^2 : mean frequency mismatch
        # control: A against its own 2-tick 8-corner law
        Am=np.array([np.fft.fftn(field(A,t-2,np.zeros(3))[a]) for a in range(3)]);Ap=np.array([np.fft.fftn(field(A,t+2,np.zeros(3))[a]) for a in range(3)]);A0=np.array([np.fft.fftn(field(A,t,np.zeros(3))[a]) for a in range(3)])
        sym8=2*(np.cos(KX)*np.cos(KY)*np.cos(KZ)-1)
        ectl=fn(Ap+Am-2*A0-sym8*A0)/fn(Ap+Am-2*A0)
        # check the 1-tick scalar law against ONE quantum too (should fail: single quantum has theta not w_s)
        rows.append(dict(t=t,eop=float(eop),eideal=float(eid),ectl=float(ectl)))
    print(name,m1,m2,'sigma',SIG,'(link identity err %.1e)'%chk)
    for r in rows: print('  t=%3d  operator residual of the scalar net law: %.3e   |h - h_ideal(w_s)|/|h|: %.3e   control (one quantum, own 2-tick law): %.1e'%(r['t'],r['eop'],r['eideal'],r['ectl']))
    json.dump(rows,open(HERE+'/B1_%s_s%g.json'%(name,SIG),'w'),indent=1)
if __name__=='__main__':
    cfg={'z':((0,0,3),(0,0,6)),'110':((2,2,0),(4,4,0)),'111':((2,2,2),(4,4,4)),'zeq':((0,0,4),(0,0,4)),'111eq':((3,3,3),(3,3,3)),'zhi':((0,0,8),(0,0,12)),'111hi':((4,4,4),(6,6,6))}
    for w in sys.argv[1:]: runB(w,*cfg[w])
