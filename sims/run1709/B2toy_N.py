from B2toy import *
for name in ('theta','omega_s'):
    for N in (32,64,128):
        K=0.4*np.array([0,0,1.]); E=Egrid(name,K,N); row=[]
        for g in (0.2,0.5,1.0,np.pi/2,np.pi):
            phi,Emin,Emax=solve(E,g); row.append('g=%.2f %s'%(g,'%.3e'%(Emin-phi)))
        print(name,'N=%3d K=0.4 z: binding energy E_min-phi_b: '%N+' | '.join(row))
