# run 1748 A2: C4. Exact transport of the bilinear (Wigner) pair counts of a light gas on the lattice band theta(k): rho(k,K,t) = rho(k,K,0) exp(-i[theta(k+K/2)-theta(k-K/2)] t).
# Helicity-2 perturbation of an isotropic shell |k| = k0; response O(K,t) = sum_k f(khat) w(khat) e^{-i dtheta t}. Also C1 reproduction: collinear pair edge.
import numpy as np, json, os
HERE=os.path.dirname(os.path.abspath(__file__))
th=lambda k: 0.5*np.arccos(np.prod(np.cos(k),axis=-1))
def basis(n):
    a=np.array([1.,0,0]) if abs(n[0])<0.9 else np.array([0,1.,0])
    e1=np.cross(n,a); e1/=np.linalg.norm(e1); e2=np.cross(n,e1); return (e1+1j*e2)/np.sqrt(2)
x,wx=np.polynomial.legendre.leggauss(500); nph=1000; ph=np.arange(nph)*2*np.pi/nph
CT,PH=np.meshgrid(x,ph,indexing='ij'); W=(wx[:,None]*np.ones(nph)[None,:])*2*np.pi/nph
N3=np.stack([np.sqrt(1-CT**2)*np.cos(PH),np.sqrt(1-CT**2)*np.sin(PH),CT],-1)
out={}
for k0 in (0.3,0.6):
  for name,Kd in (('z',[0,0,1.]),('110',[1,1,0.]),('111',[1,1,1.])):
    Kd=np.array(Kd)/np.linalg.norm(Kd)
    ep=basis(Kd)
    f=np.real((N3@ep.conj())**2)        # helicity-2 anisotropy about K
    for Kmag in (0.02,):
        K=Kmag*Kd
        k=k0*N3
        dth=th(k+K/2)-th(k-K/2)
        ts=np.linspace(0,200/(0.5*Kmag),2001)    # c K t up to 400
        # response at K: sum f*f*w e^{-i dth t}
        Ot=np.array([(W*f*f*np.exp(-1j*dth*t)).sum() for t in ts[::10]])
        tt=ts[::10]; cKt=0.5*Kmag*tt
        O0=abs(Ot[0])
        # envelope at selected cKt
        sel=[5,10,20,40,80,160]
        env=[]
        for s in sel:
            m=(cKt>s*0.9)&(cKt<s*1.1); env.append(float(np.max(np.abs(Ot[m]))/O0))
        # dominant frequency over the window cKt in [20,400]
        m=(cKt>8)&(cKt<60); sp=np.fft.fft(Ot[m]); fr=np.fft.fftfreq(m.sum(),d=(tt[1]-tt[0]))*2*np.pi
        wpk=abs(fr[np.argmax(np.abs(sp))])
        # also the response of the isotropic (helicity 0 / density) perturbation f = 1
        O1=np.array([(W*np.exp(-1j*dth*t)).sum() for t in ts[::10]])
        env1=[float(np.max(np.abs(O1[(cKt>s*0.9)&(cKt<s*1.1)]))/abs(O1[0])) for s in sel]
        # edge speed: max |d dth/dK| ~ c
        out['%s_k%g_K%g'%(name,k0,Kmag)]=dict(cKt=sel,env_hel2=env,env_scalar=env1,peak_freq_over_cK=float(wpk/(0.5*Kmag)),
             max_group_speed=float(np.max(np.abs(dth))/Kmag))
        print(name,k0,Kmag,'hel2 env',np.round(env,5),'scalar env',np.round(env1,4),'w_pk/cK %.4f'%(wpk/(0.5*Kmag)),'max dtheta/K %.4f'%(np.max(np.abs(dth))/Kmag))
# fit exponent for hel2 envelope between cKt = 40 and 320
for k,v in out.items():
    e=np.array(v['env_hel2']); s=np.array(v['cKt']); i=(s>=20)
    v['exp_hel2']=float(np.polyfit(np.log(s[i]),np.log(e[i]),1)[0]); e1=np.array(v['env_scalar']); v['exp_scalar']=float(np.polyfit(np.log(s[i]),np.log(e1[i]),1)[0])
    print(k,'power-law exponent hel2 %.2f scalar %.2f'%(v['exp_hel2'],v['exp_scalar']))
# C1 reproduction: two collinear same-direction quanta, total K along z: energy theta(k1)+theta(k2) vs omega_s(K) = 2 theta(K/2); excess for sharing z
Kz=0.2
for z in (0.5,0.4,0.3,0.1):
    d=np.array([1,1,1.])/np.sqrt(3); k1=d*z*Kz; k2=d*(1-z)*Kz
    print('C1 collinear (111) sharing',z,'E - omega_s = %.3e'%(th(k1)+th(k2)-2*th(d*Kz/2)))
json.dump(out,open(os.path.join(HERE,'A2.json'),'w'),indent=1)
