from lib88 import *
J,info=sector_J(Vst)
P_,perr=sector_basis()
res={'sector_basis_err':float(perr)}
Jt=lambda a: np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a])
J2=sum(Jt(a)@Jt(a) for a in range(3))
def Tcontent(F):
    F=F/np.linalg.norm(F); T=np.outer(F,F)
    tr=np.trace(T); A1=abs(tr)**2/3
    Tt=T-tr/3*np.eye(3)
    E1=(Tt[0,0]-Tt[1,1])/np.sqrt(2); E2=(2*Tt[2,2]-Tt[0,0]-Tt[1,1])/np.sqrt(6)
    T2=[np.sqrt(2)*Tt[0,1],np.sqrt(2)*Tt[0,2],np.sqrt(2)*Tt[1,2]]
    wE=abs(E1)**2+abs(E2)**2; wT=sum(abs(x)**2 for x in T2); tot=A1+wE+wT
    return dict(A1=float(A1/tot),E=float(wE/tot),T2=float(wT/tot))
rows=[]
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('110',[1,1,0]),('123',[1,2,3])]:
    n=np.array(n,float); n/=np.linalg.norm(n)
    for K in [0.05,0.2,0.5,1.0]:
        k=K*n/2; b=bands(k)
        # helicity-+2 state: whichever of qp,qm has J_n=+2 in the product
        Jn=sum(n[a]*Jt(a) for a in range(3))
        best=None
        for l in ['qp','qm']:
            v=b[l][0]/np.linalg.norm(b[l][0]); psi=np.kron(v,v)
            jn=(psi.conj()@Jn@psi).real; j2=(psi.conj()@J2@psi).real
            F=P_.conj().T@v; wtrip=float(np.linalg.norm(F)**2)
            ph=2*b[l][1]
            d=dict(dir=name,K=K,band=l,Jn=float(jn),J2=float(j2),triplet_weight=wtrip,pair_phase_minus_pm_oms=float(min(abs(np.exp(1j*ph)-np.exp(1j*omnet(K*n))),abs(np.exp(1j*ph)-np.exp(-1j*omnet(K*n))))),
                   light_theta_K=float(theta(K*n)),oms_K=float(omnet(K*n)),**Tcontent(F))
            # forward/back block weights of psi (8x8)
            Psi=psi.reshape(8,8); d['blocks']=dict(FF=float(np.linalg.norm(Psi[:4,:4])**2),BB=float(np.linalg.norm(Psi[4:,4:])**2),FB=float(np.linalg.norm(Psi[:4,4:])**2+np.linalg.norm(Psi[4:,:4])**2))
            rows.append(d)
res['helicity2_rows']=rows
for d in rows:
    if abs(d['Jn']-2)<0.2 or abs(d['Jn']+2)<0.2: print(d['dir'],d['K'],d['band'],'Jn %.5f J2 %.5f trip %.4f'%(d['Jn'],d['J2'],d['triplet_weight']),'A1 %.3f E %.3f T2 %.3f'%(d['A1'],d['E'],d['T2']),'blocks',{a:round(b,3) for a,b in d['blocks'].items()},'phase err %.1e'%d['pair_phase_minus_pm_oms'],'theta(K) %.6f oms(K) %.6f'%(d['light_theta_K'],d['oms_K']))
# speeds: tensor band vs light, relative difference (omega_s(K)-theta(K))/theta(K) vs K^2 at (111)
sp=[]
for K in [0.05,0.1,0.2,0.4,0.8]:
    n=np.array([1,1,1])/np.sqrt(3); sp.append((K,float((omnet(K*n)-theta(K*n))/theta(K*n)), float((omnet(K*n)-theta(K*n))/theta(K*n)/K**2)))
res['rel_diff_tensor_minus_light_111']=sp; print(sp)
# check series: omega_s^2 - theta^2 = Q4/16 ?
for K in [0.05,0.1]:
    kk=K*np.array([1,.6,-.3]); Q4=sum(kk[a]**2*kk[b]**2 for a,b in [(0,1),(0,2),(1,2)])
    print('Q4/16 check',omnet(kk)**2-theta(kk)**2,Q4/16, 'oms^2 +Q4/48 -k^2/4',omnet(kk)**2+Q4/48-kk@kk/4,'th^2+Q4/12-k^2/4',theta(kk)**2+Q4/12-kk@kk/4)
json.dump(res,open('res5.json','w'),indent=1,default=float)
