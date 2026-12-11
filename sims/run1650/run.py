import json, mpmath as mp
mp.mp.dps=30
G0=mp.gamma(mp.mpf(1)/4)**4/(4*mp.pi**3)
k3=3*G0-1                      # 3G0-1
mmax=1/(2*k3)                  # m_max/T
GI=48/mp.pi**2; Gb=24/mp.pi**2; GII=24/(mp.pi**2*k3)
out={'G0':float(G0),'mmax_over_T':float(mmax),'G_swap':float(GI),'G_beat':float(Gb),'G_II':float(GII),
     'Tmin_one_walker_quarter_turn':float(1/mmax)}
# constraint: body of W walkers at rate 2nu/pi per tick needs rate*W <= mmax*T
out['nu_max_for_W_over_T']={}
rows=[]
for name,T in [('1 (a: whole count)',1),('2 tick+bit',2),('4 lines',4),('5 chi a cell',5),('8 link-ends',8),
               ('30 a day',30),('240 roots',240),('248 steps a link',248),('992=4x248',992),('1920 light roots',1920),('1984=8x248',1984)]:
    for W in (1,2):
        r=W/T
        Gs=GI*r; Gbt=Gb*r
        # quarter-turn body allowed? needs W/T <= mmax
        ok = r<=mmax
        nu_cap = min(mp.pi/2, (mp.pi/2)*mmax/r)
        rows.append(dict(T=name,W=W,W_over_T=r,G_swap=float(Gs),G_beat=float(Gbt),
                step_swap_over_lP=float(1/mp.sqrt(Gs)),step_beat_over_lP=float(1/mp.sqrt(Gbt)),
                quarter_turn_ok=bool(ok),nu_cap=float(nu_cap)))
out['table']=rows
# T for step = Planck length (G=1) : swap/beat
out['T_if_step_is_lP']={'swap':float(GI),'beat':float(Gb)}
out['step_min_over_lP_from_Gle_GII']=float(1/mp.sqrt(GII))
# linearity of demanded marks (below cap) and exact one-place delivery
kap=3*G0-2
def deliver(T,m):               # exact: demanded m below cap
    x=2*m/T; q=x/(1-kap*x); return T*q/(2*(1+q*kap)), q
lin=[]
for W in (1,2,3):
    T=40.0; nu=0.1; m=2*nu/mp.pi*W
    d,q=deliver(T,m); lin.append((W,float(m),float(d),float(q),float(12*d/(mp.pi*T)/ (nu))))
out['linearity (W, demanded m, delivered, q, M_cube/nu)']=lin
# age lead (guide only; measured l_P and age from memory)
lP=mp.mpf('1.616255e-35'); res={}
for lab,R in (('c*age 13.8Gyr',mp.mpf('1.306e26')),('radius 4.4e26',mp.mpf('4.4e26'))):
    for nm,K in (('swap',48/mp.pi**2),('beat',24/mp.pi**2)):
        s=(lP**2*R/K)**(mp.mpf(1)/3)       # s^3 = lP^2 R /K   [G=K/T, T=R/s, G=(lP/s)^2]
        N=R/s
        res[lab+' '+nm]=dict(step_m=float(s),step_over_lP=float(s/lP),T_ticks=float(N),log2T=float(mp.log(N,2)),G=float(K/N))
res['age in ticks if step=lP (c*age/lP)']=float(mp.mpf('1.306e26')/lP); res['log2 of that']=float(mp.log(mp.mpf('1.306e26')/lP,2))
res['(lP^2 R)^(1/3) m']=float((lP**2*mp.mpf('1.306e26'))**(mp.mpf(1)/3))
out['age_lead']=res
# T even + one walker quarter turn
import math
out['smallest_even_T_for_W1']=2*math.ceil(float(1/mmax)/2); out['smallest_even_T_for_W2']=2*math.ceil(float(2/mmax)/2)
out['G_at_T8']={'swap':float(GI/8),'beat':float(Gb/8)}
json.dump(out,open('<local-path>','w'),indent=1)
for r in rows: print(r)
print({k:v for k,v in out.items() if k!='table'})
