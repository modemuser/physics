import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
np.set_printoptions(precision=5,suppress=True,linewidth=170)
OUT={}
phi,err=sector_basis(); OUT['basis_err']=err
fl_=np.array(fl,float)
W4={'1':np.ones(4),'tx':fl_[:,0],'ty':fl_[:,1],'tz':fl_[:,2]}
names=[(n,s) for n in W4 for s in (1,-1)]
Wal=np.array([np.r_[W4[n],s*W4[n]]/np.sqrt(8) for n,s in names]).T   # columns: 1+,1-,tx+,tx-,ty+,ty-,tz+,tz-
# E-triplet in Cartesian order matches phi columns? check phi columns == Walsh columns
for a in range(3):
    j=[i for i,(n,s) in enumerate(names) if np.allclose(Wal[:,i],phi[:,a].real) or np.allclose(Wal[:,i],-phi[:,a].real)]
OUT['phi_cols_are_walsh']=[names[[i for i in range(8) if min(abs(Wal[:,i]-phi[:,a].real).max(),abs(Wal[:,i]+phi[:,a].real).max())<1e-9][0]] for a in range(3)]
def hat_cross(n): return np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]])
def rot(n,th): return np.outer(n,n)+np.cos(th)*(np.eye(3)-np.outer(n,n))+np.sin(th)*hat_cross(n)
def triplet(k,gauge='lowdin'):
    b=bands(k); vs=[b['pi'][0],b['qp'][0],b['qm'][0]]
    Pi=sum(np.outer(v,v.conj()) for v in vs)
    X=Pi@phi; u,s,vh=np.linalg.svd(X,full_matrices=False); T=u@vh
    v0=b['pi'][0]; return T,Pi,v0,s
rng=np.random.default_rng(11)
# 1. exact rotation form
mx_im=0; mx_rot=0; mx_static=0; sgn_count={'+':0,'-':0}; mx_unit=0
for _ in range(300):
    k=rng.uniform(-3.1,3.1,3)
    T,Pi,v0,s=triplet(k)
    mx_unit=max(mx_unit,abs(T.conj().T@T-np.eye(3)).max())
    U=Vst(k); h=T.conj().T@U@T
    mx_im=max(mx_im,abs(h.imag).max())
    n=T.conj().T@v0; n=n*np.exp(-1j*np.angle(n[np.argmax(abs(n))])); mx_im=max(mx_im,abs(n.imag).max()); n=n.real
    th=theta(k)
    e1=abs(h.real+rot(n,th)).max(); e2=abs(h.real+rot(n,-th)).max()
    mx_rot=max(mx_rot,min(e1,e2)); sgn_count['+' if e1<e2 else '-']+=1
    mx_static=max(mx_static,abs(U@v0+v0).max())
OUT['exact_rotation']={'max_imag_h':mx_im,'max_err_h_equals_minus_R(n,+-theta)':mx_rot,'sign_of_rotation_counts':sgn_count,'static_exact_|Vv0+v0|':mx_static,'T_isometry':mx_unit}
# sign of rotation vs the signs of the k components (the hand)
rows=[]
for k in ([0.3,0.2,0.1],[0.3,0.2,-0.1],[0.3,-0.2,0.1],[-0.3,0.2,0.1],[0.1,0.2,0.3],[0.5,0.5,0.5],[-0.5,0.5,0.5]):
    k=np.array(k);T,Pi,v0,s=triplet(k);U=Vst(k);h=(T.conj().T@U@T).real
    n=T.conj().T@v0; n=(n*np.exp(-1j*np.angle(n[np.argmax(abs(n))]))).real
    th=theta(k); e1=abs(h+rot(n,th)).max(); e2=abs(h+rot(n,-th)).max()
    # orient n along k
    sg=np.sign(n@k); rows.append((k.tolist(),'R(+theta) about n' if e1<e2 else 'R(-theta) about n','n.k sign %+d'%sg))
OUT['rotation_sign_table']=rows
# 2. transversality in two gauges
def dirs_test(kn,mags):
    out=[]
    for m in mags:
        k=m*np.array(kn,float)/np.linalg.norm(kn)
        T,Pi,v0,s=triplet(k); v0r=np.real(v0*np.exp(-1j*np.angle(v0[np.argmax(abs(v0))])))
        nL=T.conj().T@v0; nL=(nL*np.exp(-1j*np.angle(nL[np.argmax(abs(nL))]))).real
        nW=phi.conj().T@v0; nW=(nW*np.exp(-1j*np.angle(nW[np.argmax(abs(nW))]))).real; nWn=nW/np.linalg.norm(nW)
        cands={'k':k,'sin k':np.sin(k),'2sin(k/2)':2*np.sin(k/2),'tan(k/2)':np.tan(k/2),'sin(k/2)cos(k/2)^-1.. tan(k/4)':np.tan(k/4)}
        r={'|k|':m,'theta':float(theta(k)),'sv_min(phi->bundle)':float(s.min()),'scalar_amp(1+)':float(abs(Wal[:,0]@v0r)),'B_amp(antisym)':float(np.linalg.norm(Wal[:,[1,3,5,7]].T@v0r))}
        for nm,c in cands.items():
            c=c/np.linalg.norm(c)
            r['angle_lowdin_vs_'+nm]=float(np.arccos(min(1,abs(c@nL)/np.linalg.norm(nL))))
            r['angle_walsh_vs_'+nm]=float(np.arccos(min(1,abs(c@nWn))))
        out.append(r)
    return out
OUT['transversality']={}
for kn in ((1,2,3),(1,1,1),(1,1,0),(1,0,0)):
    OUT['transversality'][str(kn)]=dirs_test(kn,[0.05,0.1,0.2,0.4,0.8,1.6])
# scaling exponents of the angle (lowdin vs tan(k/2), walsh vs tan(k/2))
for kn in ('(1, 2, 3)','(1, 1, 1)'):
    tr=OUT['transversality'][kn]
    for key in ('angle_lowdin_vs_tan(k/2)','angle_walsh_vs_tan(k/2)','angle_walsh_vs_k','angle_lowdin_vs_k'):
        a=[r[key] for r in tr[:3]]; m=[r['|k|'] for r in tr[:3]]
        OUT['transversality'][kn+'_exp_'+key]=float(np.polyfit(np.log(m),np.log(np.maximum(a,1e-18)),1)[0])
# 3. E.B for helicity states in the local (Walsh) gauge vs dressed gauge
rows=[]
for kn in ((1,2,3),(1,1,1),(0,0,1)):
    for m in (0.05,0.1,0.2,0.4,0.8):
        k=m*np.array(kn,float)/np.linalg.norm(kn); b=bands(k)
        for nm in ('qp','qm'):
            v=b[nm][0]
            Fw=phi.conj().T@v; Fw=Fw*np.exp(-1j*np.angle(Fw[np.argmax(abs(Fw))]))
            T,Pi,v0,s=triplet(k); Fd=T.conj().T@v; Fd=Fd*np.exp(-1j*np.angle(Fd[np.argmax(abs(Fd))]))
            rows.append({'dir':kn,'|k|':m,'band':nm,'weight_in_Walsh_E':float(np.linalg.norm(Fw)**2),'|F.F|/|F|^2 walsh (E.B, |E|-|B|)':float(abs(Fw@Fw)/(np.linalg.norm(Fw)**2)),'|F.F|/|F|^2 dressed':float(abs(Fd@Fd)/np.linalg.norm(Fd)**2),'|F.k|/(|F||k|) walsh':float(abs(Fw@k)/(np.linalg.norm(Fw)*m)),'|F.tan(k/2)|/..walsh':float(abs(Fw@np.tan(k/2))/(np.linalg.norm(Fw)*np.linalg.norm(np.tan(k/2)))),'|F.n|dressed':float(abs(Fd@(T.conj().T@v0).real)/np.linalg.norm(Fd))})
OUT['EB_helicity']=rows
# 4. compression of the local E-triplet
rows=[]
for m in (0.05,0.1,0.2,0.4,0.8):
    k=m*np.array([1,2,3.])/np.sqrt(14); T,Pi,v0,s=triplet(k); hloc=phi.conj().T@Vst(k)@phi; h=T.conj().T@Vst(k)@T
    rows.append({'|k|':m,'||phiVphi - (-R)||':float(abs(hloc.real+0).max()*0+np.linalg.norm(hloc-h)),'phi V phi unitarity defect':float(np.linalg.norm(hloc.conj().T@hloc-np.eye(3)))})
OUT['local_compression']=rows
# 5. 4-square identity and exact second-order lattice wave equation
mx=0;mx2=0;mx3=0
for _ in range(300):
    k=rng.uniform(-3.1,3.1,3); c=np.cos(k/2); s=np.sin(k/2)
    lhs=(1-np.prod(np.cos(k)))/2
    rhs=(s[0]*c[1]*c[2])**2+(s[1]*c[0]*c[2])**2+(s[2]*c[0]*c[1])**2+np.prod(s)**2
    mx=max(mx,abs(lhs-rhs)); mx2=max(mx2,abs(np.sin(theta(k))**2-lhs))
    # wave equation on bands: V^2+V^-2-2 on the +-theta bands = -4 sin^2 theta
    U=Vst(k); b=bands(k); worst=0
    for nm in ('tp','tm','qp','qm'):
        v=b[nm][0]; lhsv=U@U@v+np.linalg.inv(U@U)@v-2*v; worst=max(worst,abs(lhsv+ (2-2*np.prod(np.cos(k)))*v).max())
    mx3=max(mx3,worst)
OUT['four_squares_identity_err']=mx; OUT['sin2theta_err']=mx2; OUT['wave_eq_2tick_on_theta_bands_err']=mx3
# relation to quaternion: the 4 numbers (s_a c_b c_c, s_x s_y s_z) = vector part and... check |q|^2
# 6. Gauss exactness: static state real, V v0 = -v0, independent of k: and the longitudinal gauge functional conserved
# 7. Cayley form (R-1) = tan(th/2) n x (R+1)
mx=0
for _ in range(100):
    k=rng.uniform(-3,3,3);T,Pi,v0,s=triplet(k);U=Vst(k);h=(T.conj().T@U@T).real
    n=T.conj().T@v0; n=(n*np.exp(-1j*np.angle(n[np.argmax(abs(n))]))).real
    Rm=-h; th=theta(k)
    # which sign
    for sg in (1,-1):
        t=np.tan(sg*th/2)
        e=abs((Rm-np.eye(3))-t*hat_cross(n)@(Rm+np.eye(3))).max()
        if sg==1: e1=e
        else: e2=e
    mx=max(mx,min(e1,e2))
OUT['cayley_leapfrog_err']=mx
# 8. antiperiodicity and symmetries
k=rng.uniform(-2,2,3); OUT['V(k+2pi e_x)+V(k)']=float(abs(Vst(k+np.array([2*np.pi,0,0]))+Vst(k)).max()); OUT['V real']=float(abs(Vst(k).imag).max())
# 9. static vector structure at an axis: exact quarter angle
rows=[]
for m in (0.4,0.8,1.6,2.4):
    k=np.array([0,0,m]);b=bands(k);v0=b['pi'][0];v0=np.real(v0*np.exp(-1j*np.angle(v0[np.argmax(abs(v0))])))
    rows.append({'k':m,'E_z':float(Wal[:,2]@v0),'scalar':float(Wal[:,0]@v0),'cos(k/4)':float(np.cos(m/4)),'sin(k/4)':float(np.sin(m/4))})
OUT['axis_static']=rows
json.dump(OUT,open('<local-path>','w'),indent=1,default=float)
for kk in ('basis_err','phi_cols_are_walsh','exact_rotation','rotation_sign_table','four_squares_identity_err','sin2theta_err','wave_eq_2tick_on_theta_bands_err','cayley_leapfrog_err','V(k+2pi e_x)+V(k)','V real','axis_static'):
    print(kk,OUT[kk])
for kn in ('(1, 2, 3)','(1, 1, 1)'):
    for key in OUT['transversality']:
        if key.startswith(kn+'_exp'): print(key,OUT['transversality'][key])
for r in OUT['transversality']['(1, 2, 3)']: print({a:round(b,5) for a,b in r.items() if a in ('|k|','theta','scalar_amp(1+)','B_amp(antisym)','angle_lowdin_vs_tan(k/2)','angle_walsh_vs_tan(k/2)','angle_walsh_vs_k','angle_walsh_vs_sin k','angle_walsh_vs_2sin(k/2)','angle_lowdin_vs_k')})
for r in OUT['EB_helicity'][:10]: print({a:(round(b,6) if not isinstance(b,str) and not isinstance(b,tuple) else b) for a,b in r.items()})
for r in OUT['local_compression']: print(r)
