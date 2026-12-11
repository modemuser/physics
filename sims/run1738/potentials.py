import numpy as np
c=299792.458
G_M_sun=1.32712440018e20; AU=1.495978707e11; c2=c**2*1e6
Phi_sun=G_M_sun/(AU*c2)
Phi_earth=3.986004418e14/(6.371e6*c2)
e=0.0167
print('Phi_sun at 1AU',Phi_sun,' Earth surface',Phi_earth)
print('annual p-p of Phi_sun',2*e*Phi_sun,' half',e*Phi_sun)
k=56.144; d0=2/9
short=7.881e-7
for nm,v in [('Sun 369.82',369.82),('Earth mean rms 371.02',371.02),('Earth min 340.65',340.65),('Earth max 399.08',399.08)]:
    b2h=(v/c)**2/2
    gap=short-b2h
    print(nm,'v2/2=%.4e'%b2h,'gap=%.3e'%gap,'frac of shortfall=%.4f'%(b2h/short),'  Phi needed=%.3e'%gap, ' sun+earth=%.3e'%(Phi_sun+Phi_earth), ' total=%.4e (%.4f of shortfall)'%(b2h+Phi_sun+Phi_earth,(b2h+Phi_sun+Phi_earth)/short))
# Galaxy potential guide: v_esc ~ 550 km/s at Sun -> Phi=vesc^2/2c^2 ; flat curve vc=230: Phi(R)-Phi(Rmax) = vc^2 ln(Rmax/R)/c^2
print('Galaxy Phi from vesc 500..600:',[(v/c)**2/2 for v in (500,550,600)])
print('Galaxy flat curve vc=230, ln(Rmax/R)=1..3:',[(230/c)**2*l for l in (1,2,3)])
print('whole shortfall',short)
# clock reading delta=(2/9)(1-Phi-v^2/2): d ln(mu/e)
print('const shift from Sun Phi, clock reading: dln(mu/e)=',k*d0*Phi_sun, ' share reading (-1/3):',k*d0*Phi_sun/3)
print('annual p-p, clock reading: dln(mu/e)=',k*d0*2*e*Phi_sun,' share reading',k*d0*2*e*Phi_sun/3)
print('kinetic annual p-p (run1728):',k*d0*(1.7721e-6-1.2912e-6)/2)
print('ratio kinetic/grav annual',k*d0*(1.7721e-6-1.2912e-6)/2/(k*d0*2*e*Phi_sun))
# sidereal/ diurnal Earth potential none.
# neighbours: the sky's annual dipole phase: kinetic max when velocity along apex; grav max at perihelion (early Jan)
