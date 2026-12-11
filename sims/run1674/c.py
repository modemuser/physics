"""run1674 part c: table of the tower's 3x3 circulants, Koide positivity window, phase readings."""
import json, itertools
import numpy as np, sympy as sp
OUT={}
w=np.exp(2j*np.pi/3)
Pm=np.roll(np.eye(3),1,axis=0)   # cyclic shift, P^3=1
def circ(a,b,bp): return a*np.eye(3)+b*Pm+bp*Pm.T
def eig(a,b,bp): return [a+b*w**n+bp*w**(-n) for n in range(3)]
def Qk(lams):
    l=np.abs(np.array(lams)); s=l.sum(); return float((l**2).sum()/s**2) if s>0 else None
def entry(name,a,b,bp,note=''):
    lam=eig(a,b,bp); herm=abs(bp-np.conj(b))<1e-12 and abs(np.imag(a))<1e-12
    ratio=abs(b)/abs(a) if abs(a)>1e-12 else float('inf')
    return dict(name=name,a=complex(a),b=complex(b),bprime=complex(bp),abs_b_over_a=ratio,delta_arg_b=float(np.angle(b)),hermitian=bool(herm),
                eig_moduli=[round(abs(x),6) for x in lam],Q_of_moduli=Qk(lam),note=note)
T=[]
T.append(entry('E8 coupling Y (P-invariant vacuum): Y=c(P-P^-1), c=1',0,1,-1,'exact: run1674 b.py: blocks (0,-1,1)/(0,1,-1); Hermitian form iY has b=i, delta=pi/2'))
T.append(entry('E8 Hermitian form iY',0,1j,-1j,'a=0, delta=pi/2'))
T.append(entry('E8 meeting operator Y Y^T = 2-P-P^-1 (c=1)',2,-1,-1,'delta=pi'))
T.append(entry('tower wheel overlaps (2,-1,-1)/9 = (2/9)cos(2 pi k/3) (run 746, tower; a counts)',2/9,-1/9,-1/9,'same shape as Y Y^T with c^2=1/9'))
T.append(entry('crossing graph on 3 copies J3-1 (BOT/CRY-644 B=(J4-1)x K16)',0,1,1,'a=0,delta=0'))
T.append(entry('ring-of-3 scattering (2/3)J-1 (q=3, BOD-016 type)',-1/3,2/3,2/3,'unitary: all moduli 1'))
T.append(entry('K4 scattering (2/4)J-1 restricted to 3 of 4 links',-1/2,1/2,1/2,'not unitary on the block'))
T.append(entry('cyclic shift P (thirds of a tick, rotor 1,2,3; BOT-339)',0,1,0,'not Hermitian; unitary'))
T.append(entry('(1+L)/sqrt2 with L=(P-P^-1)/sqrt3 (BOT-339 round, eighth turn)',1/np.sqrt(2),1/np.sqrt(6),-1/np.sqrt(6),'on the doublet a turn by pi/4; non-Hermitian'))
# events of two
H2=np.array([[1,1],[1,-1]])/np.sqrt(2)
def E(i,j):
    M=np.eye(3)
    M[np.ix_([i,j],[i,j])]=H2
    return M
Gt=E(2,0)@E(1,2)@E(0,1)    # E31 E23 E12 : fixed order
Pc=Pm
C=sum(np.linalg.matrix_power(Pc,k)@Gt@np.linalg.matrix_power(Pc,-k%3) for k in range(3))/3
OUT['G_threeEvents']=Gt.round(4).tolist(); OUT['G_shares']=(Gt**2).round(4).tolist()
OUT['G_is_circulant']=bool(np.allclose(Gt,circ(Gt[0,0],Gt[1,0],Gt[2,0])))
OUT['G_distance_to_its_cyclic_average']=float(np.linalg.norm(Gt-C))
OUT['G_cyclic_average_first_col']=C[:,0].round(6).tolist()
# two events only (E23 E12): first column
G2=E(1,2)@E(0,1)
OUT['two_events_E23E12_columns']=G2.round(4).tolist()
OUT['two_events_column1_over_stay']=abs(G2[1,0])/abs(G2[0,0]) if False else None
col=G2[:,0]; OUT['two_events_amplitudes_col1']=col.round(6).tolist(); OUT['two_events_ratio_move_over_stay']=float(abs(col[1])/abs(col[0]))
OUT['two_events_shares_col1']=(col**2).round(6).tolist()
T.append(entry('Brannen target: 1+(e^{i d}P+e^{-i d}P^-1)/sqrt2 at d=2/9',1,np.exp(1j*2/9)/np.sqrt(2),np.exp(-1j*2/9)/np.sqrt(2),'the aim'))
T.append(entry('lazy row (1/sqrt2,1/2,1/2): shares (1/2,1/4,1/4)',1/np.sqrt(2),0.5,0.5,'delta=0; from column of E23E12 up to signs; not a circulant of the tower'))
OUT['table']=T
for t in T: print(t['name'][:70].ljust(72),'|b|/a=%.4f'%t['abs_b_over_a'],'delta=%.4f'%t['delta_arg_b'],t['eig_moduli'],'Q=%s'%(round(t['Q_of_moduli'],4) if t['Q_of_moduli'] else None))
# ---- Koide symbolic
a,r,d=sp.symbols('a r d',positive=True)
lam=[a*(1+2*r*sp.cos(d+2*sp.pi*n/3)) for n in range(3)]
Q=sp.simplify(sum(l**2 for l in lam)/sum(lam)**2)
OUT['Q_symbolic_signed']=str(Q); print('Q symbolic',Q)
# positivity window for r=1/sqrt2
def lam_n(r,d,n): return 1+2*r*np.cos(d+2*np.pi*n/3)
ds=np.linspace(-np.pi,np.pi,720001)
pos=np.all([lam_n(1/np.sqrt(2)*1,ds,n)>=0 for n in range(3)],axis=0)
# eigenvalue is 1+sqrt2 cos  => 2r=sqrt2, r=1/sqrt2
ok=ds[pos]
# windows
edges=[]
prev=False
for i,p in enumerate(pos):
    if p!=prev: edges.append(float(ds[i])); prev=p
OUT['positivity_edges_delta_rad_for_r=1/sqrt2']=edges
OUT['pi/12']=float(np.pi/12)
d0=2/9
lam0=[1+np.sqrt(2)*np.cos(d0+2*np.pi*n/3) for n in range(3)]
OUT['eigenvalues_at_delta_2/9']=lam0
m=[l**2 for l in lam0]
OUT['masses_ratios_at_2/9 (e=n1,mu=n2,tau=n0)']={'mu/e':m[2]/m[1],'tau/mu':m[0]/m[2],'tau/e':m[0]/m[1]}
OUT['Q_at_2/9_signed']=sum(m)/sum(lam0)**2
# delta=pi/2, r=1/sqrt2: negative eigenvalue
lp=[1+np.sqrt(2)*np.cos(np.pi/2+2*np.pi*n/3) for n in range(3)]
OUT['eigenvalues_at_pi/2_r=1/sqrt2']=lp; OUT['Q_signed_at_pi/2']=sum(l*l for l in lp)/sum(lp)**2; OUT['Q_moduli_at_pi/2']=Qk(lp)
OUT['mass_ratios_at_pi/2_r=1/sqrt2 (sorted)']=sorted(l*l for l in lp)
# tau mass from e,mu at delta=2/9 vs delta fit
# ---- phase readings
mod=2*np.pi/3
def dist(dl):   # distance of dl to the set {+-2/9 + 2 pi j/3}
    x=(dl-2/9+mod/2)%mod-mod/2; y=(dl+2/9+mod/2)%mod-mod/2
    return min(abs(x),abs(y))
rd=[]
for k in list(range(1,25))+[30]:
    rd.append((k,k*2/9,dist(k*2/9)))
OUT['ticks_per_copy_hop_k: (k, hop phase k*2/9, distance to {+-2/9 mod 2pi/3})']=[(k,round(p,5),round(x,5)) for k,p,x in rd]
OUT['k_values_with_distance<1e-9']=[k for k,p,x in rd if x<1e-9]
# fractional readings
for name,val in [('third of a tick per hop (2/27)',2/27),('1/3 tick x 2/9 ... same','2/27'),('hop = 8 ticks of 24: 16/9',16/9),('one tick per three hops: flux 2/9, hop 2/27',2/27)]:
    pass
OUT['flux_around_triangle_3delta']=3*2/9
# finite symmetry angles
best=[]
for N in range(2,400):
    for j in range(1,N):
        ang=2*np.pi*j/N
        dd=dist(ang)
        if dd<2e-3: best.append((dd,N,j,ang))
best.sort()
OUT['closest_rational_turn_angles_2pi*j/N_to_the_set (dist,N,j)']=[(float(x[0]),x[1],x[2]) for x in best[:8]]
fit_lo,fit_hi=0.222219,0.222231
OUT['any_2pi*j/N<400_in_fit_range_mod_symmetries']=[ (N,j) for dd,N,j,ang in best if (abs(((ang)+mod/2)%mod-mod/2)>=0 and any(fit_lo<=abs(x)<=fit_hi for x in [((ang+mod/2)%mod-mod/2),])) ]
OUT['2/(9 pi)_rational?']='irrational: pi is transcendental, so 2/9 is not a rational multiple of pi (Lindemann)'
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT.items():
    if k!='table': print(k,':',v)
