"""run1648 part A (analytic, mpmath): identity G_I/G_II, one-place curves, entropy list; part of toy two-level."""
import json, numpy as np, mpmath as mp
mp.mp.dps=30
G0=mp.gamma(mp.mpf(1)/4)**4/(4*mp.pi**3); kap=3*G0-2
mmax=1/(2*(3*G0-1)); Mmax_cube=12*mmax/mp.pi; Mmax_ax=2*Mmax_cube
GI=48/mp.pi**2; GII=24/(mp.pi**2*(3*G0-1)); Gb=24/mp.pi**2
R={}
R['G0']=float(G0); R['kappa']=float(kap); R['m_max_over_T']=float(mmax); R['M_max_cube']=float(Mmax_cube); R['M_max_ax']=float(Mmax_ax)
R['G_I']=float(GI); R['G_II']=float(GII); R['G_beat']=float(Gb)
R['GI_over_GII']=float(GI/GII); R['2(3G0-1)']=float(2*(3*G0-1)); R['T_over_mmax']=float(1/mmax)
R['Gbeat_over_GII']=float(Gb/GII); R['3G0-1']=float(3*G0-1)
R['identity_check']=float(GI/GII-1/mmax)
# nu_1: largest mass a one-place body can have under rate rules
nu1_swap=mp.pi/(4*(3*G0-1)); nu1_beat=mp.pi/(2*(3*G0-1))
R['nu1_swap']=float(nu1_swap); R['nu1_swap_alt']=float(mp.pi/2*mmax); R['nu1_beat']=float(nu1_beat)
R['GI_nu1_equals_Mmax']=float(GI*nu1_swap-Mmax_ax)
R['G_light_to_G_pi2_ratio_chance']=float(1/(3*G0-1))
R['Mmax_ax_over_(pi/2)']=float(Mmax_ax/(mp.pi/2))
# curves
def G_chance(nu): return Gb/(1+2*kap*nu/mp.pi)
def G_swapcap(nu): return min(GI, Mmax_ax/nu)
def G_beatcap(nu): return min(Gb, Mmax_ax/nu)
nus=[0.01,0.05,0.1,0.2,float(nu1_swap),0.3,float(nu1_beat),0.7,1.0,1.2,float(mp.pi/2)]
R['curve']=[dict(nu=n,swap_cap=float(G_swapcap(n)),beat_cap=float(G_beatcap(n)),chance=float(G_chance(n)),
          q_swap=float(min(1,(4*n/mp.pi)/(1-kap*4*n/mp.pi))) if 4*n/mp.pi*kap<1 else 1.0,
          q_chance=2*n/float(mp.pi)) for n in nus]
# 1 percent departure of each curve from its small-nu value
R['one_percent']=dict(swap_cap=float(nu1_swap),beat_cap=float(nu1_beat),chance=float(0.01*mp.pi/(2*kap)/(1-0.01)))
# first order: swap cap departs by 1% where Mmax/nu = 0.99 GI: nu = Mmax/(0.99 GI)
R['one_percent']['swap_cap_exact']=float(Mmax_ax/(0.99*GI))
# if swap-rate rule with one-place saturation is blended: demanded q (swap) = x/(1-kap x), x=4nu/pi; 1% of q below 1 at:
# qualifies as the 'effective chance' at nu1: 1
# which chance q does the rate rule need at the walk's quarter turn? infinite (>1): demand m=T needs q->inf
# the chance universality curve of run1641: q(nu)=pi G nu/(12 - pi G kap nu) with G=G_II
R['q_univ_small_nu_slope']=float(mp.pi*GII/12)
# entropy
M=Mmax_ax; A=16*mp.pi*M**2
R['horizon']=dict(M_ax=float(M),iso_radius=float(M/2),areal_radius=float(2*M),area=float(A),A_over_4=float(A/4))
S_of=lambda G: A/(4*G)
R['S_nats']=dict(G_I=float(S_of(GI)),G_II=float(S_of(GII)),G_beat=float(S_of(Gb)),G_I_f34=float(S_of(GI*mp.sqrt(3)/2)),G_12pi2=float(S_of(12/mp.pi**2)))
Sn=float(A/4)  # = S*G
counts={'1 bit':np.log(2),'4 bits (forward links)':4*np.log(2),'6 bits (frozen states a place)':6*np.log(2),'8 bits (8 links)':8*np.log(2),
 '16 bits (8 links+8 neighbour link-ends)':16*np.log(2),'ln 240 (roots)':np.log(240),'ln 248':np.log(248),'ln 8':np.log(8),'ln 16':np.log(16),
 '8 nats':8.0,'6 nats':6.0,'9 links... 9 places (place+ring) ln2 each':9*np.log(2),'ln 42 (WAL-056 continuum cell areas)':np.log(42),
 'faces: A/(4 ax^2)=%.2f x ln2'%(float(A)/16):float(A)/16*np.log(2),'S needed for G_I':float(S_of(GI)),'S needed for G_II':float(S_of(GII)),
 'S for 24/pi^2':float(S_of(Gb))}
R['entropy_list']=[dict(name=k,S_nats=float(v),G_needed=float(A/4/v),bits=float(v/np.log(2))) for k,v in counts.items()]
# ---- toy two level: F/B, H=theta sigma_x per tick (F-B=cos 2 theta t), reads (full dephase in F/B basis) w.p. gamma per tick.
def flip_prob_per_read(theta,gamma,kmax=4000):
    # tau geometric >=1
    tot=0.0; pk=gamma
    ks=np.arange(1,kmax+1); p=gamma*(1-gamma)**(ks-1)
    return float((p*np.sin(theta*ks)**2).sum())
toy=[]
for th in [0.1,0.3,0.6,1.0,np.pi/2]:
    swap=2*th/np.pi
    for c in [0.25,0.5,1.0,2.0,4.0]:
        g=min(1.0,c*swap)
        fp=flip_prob_per_read(th,g)
        toy.append(dict(theta=th,gamma_over_swap=c,gamma=g,flip_per_read=fp,flip_rate=g*fp,flip_rate_over_swap=g*fp/swap,
                        free_swap=swap))
R['toy']=toy
# fixed point: marks = flips (a mark per detected bounce): need g*fp(g)=g  => fp=1; show max of fp
R['toy_max_flip_per_read']=max(t['flip_per_read'] for t in toy)
# self consistent: reads happen at rate gamma, marks=reads gamma; bounce(swap) coherent rate 2th/pi. ratio of flips to reads
json.dump(R,open('<local-path>','w'),indent=1,default=float)
for k,v in R.items():
    if k not in('toy','entropy_list','curve'): print(k,v)
print('curve');[print(c) for c in R['curve']]
print('entropy');[print(e) for e in R['entropy_list']]
print('toy');[print({k:round(v,4) for k,v in t.items()}) for t in toy]
