import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, json
from collections import Counter
out={}
# ---------------- A: 3x3 algebra
P=np.roll(np.eye(3),1,axis=0)   # P e_c = e_{c+1}
R=np.eye(3)[[0,2,1]]
def Mof(d): u=np.exp(1j*d); return np.eye(3)+(u*P+np.conj(u)*P.T)/np.sqrt(2)
d0=2/9
M=Mof(d0); Mb=Mof(-d0)
assert np.allclose(M,M.conj().T) and np.allclose(M.T,Mb) and np.allclose(R@M@R,Mb)
Y=P-P.T
def sv(A): return np.sort(np.linalg.svd(A,compute_uv=False))
def row(name,A):
    s=sv(A); r=[float(s[2]/s[1]) if s[1]>1e-9 else None, float(s[1]/s[0]) if s[0]>1e-9 else None]
    Q=float(s.sum()/np.sqrt(s).sum()**2)
    return {'name':name,'sv':[float(x) for x in s],'ratios_big/mid,mid/small':r,'Q':Q}
Ks={'1':np.eye(3),'Y=P-P^-1':Y,'1+0.5Y':np.eye(3)+0.5*Y,'1+Y':np.eye(3)+Y,'1+2Y':np.eye(3)+2*Y,'R (reflection, not P-invariant)':R}
tab=[]
for kn,K in Ks.items():
    for cn,A in [('M K M',M@K@M),('M K M^T (=M K Mbar)',M@K@M.T),('M K M^dag',M@K@M.conj().T),('M^T K M (bilinear, both left-type)',M.T@K@M),('M^dag K M^dag',M.conj().T@K@M.conj().T)]:
        r=row(cn,A); r['K']=kn; tab.append(r)
out['A_table']=tab
# order-of-events version: U = H31 H23 H12 (fixed order), unitary
def H(a,b,d):
    h=np.zeros((3,3),complex); u=np.exp(1j*d)
    h[a,a]=1;h[b,b]=-1;h[b,a]=u;h[a,b]=np.conj(u); h=h/np.sqrt(2)
    c=3-a-b; h[c,c]=1; return h
H12,H23,H31=H(0,1,d0),H(1,2,d0),H(2,0,d0)
assert np.allclose(H12+H23+H31,M)
U=H31@H23@H12; Ur=H12@H23@H31
out['A_events_in_order']={'U':row('U',U),'U K U (K=1)':row('UU',U@U),'U U^T':row('UUT',U@U.T),'U^dag U^dag-type':row('Ur U',Ur@U)}
# reversing the orientation of all three events = flux -3delta
Hr=lambda: None
Mrev=H(1,0,d0)+H(2,1,d0)+H(0,2,d0)
out['A_reverse_orientation_equals_M(-d)']=bool(np.allclose(Mrev,Mb))
# eigenvalue identity
n=np.arange(3); lam=lambda d:1+np.sqrt(2)*np.cos(d+2*np.pi*n/3)
out['A_lambda_sq_ratios']=[float(x) for x in (np.sort(lam(d0)**2)[2]/np.sort(lam(d0)**2)[1],np.sort(lam(d0)**2)[1]/np.sort(lam(d0)**2)[0])]
# P-invariance of bilinear K: P^T K P = K ?
out['A_Pinvariant_bilinear']={k:bool(np.allclose(P.T@K@P,K)) for k,K in Ks.items()}
# C-conjugation: right amplitude operator = conj(M) in the basis where C = conj; with K circulant sesquilinear M K Mbar
# generic circulant K: eigenvalue test of 'kappa_n needed' for Koide in bilinear branch
kap=lam(d0)/lam(-d0)
out['A_kappa_needed_bilinear_(|lam_n/lam_-n|)']=[float(abs(x)) for x in kap]
# ---------------- B: Q as a function of c/a for K=a+cY, branches
def Qof(s): s=np.sort(s); return float(s.sum()/np.sqrt(s).sum()**2)
rs=np.array([0,0.05,0.1,0.2,0.3,0.5,0.7,1,1.5,2,3,5,10,50])
B1=[];B2=[]
for r in rs:
    K=np.eye(3)+r*Y
    B1.append((float(r),Qof(sv(M@K@M)),[float(x) for x in sv(M@K@M)]))
    B2.append((float(r),Qof(sv(M.T@K@M)),[float(x) for x in sv(M.T@K@M)]))
out['B_Q_vs_c_over_a']={'M K M':B1,'M^T K M':B2}
# fine scan: what r gives Q targets?
from scipy.optimize import brentq
fin=np.linspace(0,60,60001)
def scan(fn):
    q=np.array([Qof(sv(fn(np.eye(3)+r*Y))) for r in fin[::10]]); return float(q.min()),float(q.max())
out['B_Q_range_MKM']=scan(lambda K:M@K@M); out['B_Q_range_MTKM']=scan(lambda K:M.T@K@M)
# A different natural parameter: weight of the diagonal (stay) term w, K = w*1 inside the triangle: M_w = w + sum of sides ... Q(w)
Qw=[]
for w in [0.5,1,1.5,2,3,4]:
    Mw=(w-1)*np.eye(3)+M
    Qw.append((w,Qof(sv(Mw@Mw))))
out['B_Q_vs_identity_weight_w_(M_w=(w-1)+M, square)']=Qw
# targets from remembered masses (guide)
mu_=np.array([2.2e-3,1.27,172.7]); md_=np.array([4.7e-3,0.093,4.18]); ml_=np.array([0.511e-3,0.10566,1.77686])
out['B_Q_remembered_masses']={'up':float(mu_.sum()/np.sqrt(mu_).sum()**2),'down':float(md_.sum()/np.sqrt(md_).sum()**2),'lepton':float(ml_.sum()/np.sqrt(ml_).sum()**2)}
# identity weight a needed (M_a=a*1+ (uP+h.c.)/sqrt2 with eigenvalues a+sqrt2 cos): Q(a) with mass=eigen^2
Qa=lambda a,dl:(lambda ev:(ev**2).sum()/np.abs(ev).sum()**2)(a+np.sqrt(2)*np.cos(dl+2*np.pi*n/3))
for tgt,nm in [(0.849,'up'),(0.731,'down'),(2/3,'lepton')]:
    try:
        a=brentq(lambda a:Qa(a,d0)-tgt,0.3,3)
    except Exception as e: a=None
    out.setdefault('B_identity_weight_for_Q',{})[nm]=a
# ---------------- B2: member dependence at root level
from lib70 import *
neutral=[h for h in H if CH.electric(h)==0 and tuple(CH.colour(h))==(0,0)]
out['B_n_neutral_colourless_H']=len(neutral)
# for each member name and each pair of copies, which joining root (T3,Y)
use={}
for (i,j),h in joint.items():
    if h in neutral:
        e1=Mp[i]; nmm=stdname(e1)
        use.setdefault(nmm,Counter())[(str(CH.weak(h)),str(CH.hyper_A(h)),str(CH.electric(h)))]+=1
out['B_member_to_Higgs_component']={k:dict((str(a),b) for a,b in v.items()) for k,v in use.items()}
# does each member see same set of roots (as labelled by copy pair)?
byroot={}
for (i,j),h in joint.items():
    if h in neutral: byroot.setdefault(h,Counter())[stdname(Mp[i])]+=1
out['B_per_neutral_root_members']=[{'root':list(h),'T3':str(CH.weak(h)),'Y':str(CH.hyper_A(h)),'pairs_copies':sorted(set((copy_of[Mp[i]],copy_of[Mp[j]]) for (i,j),hh in joint.items() if hh==h)),'members':dict(c)} for h,c in byroot.items()]
# ---------------- C: fourth copy
from lib import *
res={}
alpha_idx=7
def e12(r): return emb(r)
rows=[]
for e in Mp:
    v=e12(e); w=refl12(alpha_idx,v)
    c,e8=decomp(w)
    cv_in=cvec(e)
    # E8 part as tuple of simple-root coords in tower order
    e8t=tuple(e8)
    rows.append((e,c,e8t))
cnt=Counter()
exact=[]
for e,c,e8t in rows:
    cp=copy_of[e]
    inE8=e8t in isroot
    cp2=copy_of.get(e8t) if e8t in copy_of else ('notM+' if inE8 else 'notroot')
    same_member=(mem_of.get(e8t)==mem_of[e]) if e8t in mem_of else None
    same_charge=(cvec(e8t)==cvec(e)) if inE8 else None
    diff=tuple(a-b for a,b in zip(e8t,e))
    cnt[(cp,tuple(c),cp2,same_member,same_charge,diff)]+=1
out['C_alpha_reflection_on_M+']=[{'copy':k[0],'link_coeffs':list(k[1]),'image_copy':str(k[2]),'same_member':k[3],'same_all_charges(Q,T3,Y,colour)':k[4],'E8_part_minus_E8_root':list(k[5]),'count':v} for k,v in sorted(cnt.items(),key=str)]
# pure copy-4 roots under alpha
cnt2=Counter()
for e in Mp:
    if copy_of[e]!=3: continue
    w=refl12(alpha_idx,e12(e)); c,e8=decomp(w); e8t=tuple(e8)
    cp2=copy_of.get(e8t,'-') if e8t in copy_of else ('notM+' if e8t in isroot else 'notroot')
    cnt2[(tuple(c),str(cp2),(cvec(e8t)==cvec(e)) if e8t in isroot else None,(mem_of.get(e8t)==mem_of[e]) if e8t in mem_of else None)]+=1
out['C_alpha_on_pure_copy4']=[{'link':list(k[0]),'image_copy':k[1],'same_charges':k[2],'same_member':k[3],'count':v} for k,v in cnt2.items()]
# theta and its charges, and D5 inner products
theta_r=theta
out['C_theta_charges']={'ip_with_D5_simples':[ip(theta_r,b) for b in D5],'in_A3_span':True,'cvec':[str(x) for x in cvec(theta_r)] if theta_r in isroot else None}
# copy-3 vs copy-4 A3 weights
a3=lambda r:tuple(ip(r,b) for b in A3)
out['C_A3_weights_by_copy']={c:sorted(set(a3(r) for r in Mp if copy_of[r]==c)) for c in range(4)}
# T of the roots: link coefficient content c for 'pure' =0
json.dump(out,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(out,indent=1,default=str)[:20000])
# ---- extra: Q versus identity weight a in M_a = a + (uP+h.c.)/sqrt2, masses = |eig|^2  (delta fixed 2/9 and also best delta)
def Qa2(a,dl):
    ev=a+np.sqrt(2)*np.cos(dl+2*np.pi*np.arange(3)/3); m=ev**2; return float(m.sum()/np.sqrt(m).sum()**2)
extra={}
for tgt,nm in [(0.849,'up'),(0.731,'down'),(2/3,'lepton')]:
    aa=np.linspace(-3,4,70001); q=np.array([Qa2(a,d0) for a in aa])
    idx=np.where(np.diff(np.sign(q-tgt))!=0)[0]
    extra[nm]=[float(aa[i]) for i in idx]
out['B_identity_weight_a_for_Q_at_delta_2/9']=extra
out['B_Q_max_over_a']=float(max(Qa2(a,d0) for a in np.linspace(-3,4,70001)))
out['B_a_over_modulus_ratio_note']='a in units where |b|=1/sqrt2; Koide a=1'
json.dump(out,open('<local-path>','w'),indent=1,default=str)
print(extra, out['B_Q_max_over_a'])
