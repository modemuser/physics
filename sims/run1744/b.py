import numpy as np
d=2/9
s=np.array([1+np.sqrt(2)*np.cos(d+2*np.pi*j/3) for j in range(3)])
print("amplitudes s_j = 1+sqrt2 cos(delta+2 pi j/3), delta=2/9:",s," sum",s.sum()," sum squares",(s**2).sum())
q=s**2/6; print("counts q_j = s_j^2/6 :",q," sum",q.sum())
srt=np.sort(q); print("sorted q (e,mu,tau):",srt," ratios mu/e %.3f tau/mu %.3f tau/e %.2f"%(srt[1]/srt[0],srt[2]/srt[1],srt[2]/srt[0]))
print("Koide Q=sum m/(sum sqrt m)^2 =",(s**2).sum()/(np.abs(s).sum())**2)
# if one event per tick is dealt to the three families (shares q_j) with mass angle m_j=(pi/2) q_j
mj=np.pi/2*srt; print("m_j=(pi/2) q_j (rad per tick):",mj,"  rest phase vs inertia: tan(m_j)/m_j =",np.tan(mj)/mj)
# scale (GUIDE, measured): Planck mass 1.22089e19 GeV; leptons GeV
mP=1.22089e19; ml=np.array([0.51099895e-3,0.1056583755,1.77686])
qs=ml/mP*2/np.pi
print("if tick = Planck time and m=(pi/2) q: needed q_e,mu,tau =",qs)
q0=qs[2]*6/ s.max()**2; print("-> total family count q0 = sum q_j  (q_tau = q0 * s_tau^2/6):  q0 = %.3e per tick, 1/q0=%.3e"%(q0,1/q0))
print("hbar/tick in GeV if m_tau = 0.9436*(pi/2)*hbar/tick (tick set by the family split, no Planck): %.3f GeV"%(ml[2]/(np.pi/2*q[np.argmax(q)])))
# available counts
shares={"1/2":1/2,"1/3":1/3,"2/3":2/3,"1/4":1/4,"2/9":2/9,"4/9":4/9,"8/9":8/9,"1/9":1/9,"1/15":1/15,"1/30":1/30,"1/sqrt2":1/np.sqrt(2)}
print("share  q   (pi/2)q   pi q   tan((pi/2)q)")
for n,v in shares.items(): print("%-8s %.5f %.5f %.5f %.4f"%(n,v,np.pi/2*v,np.pi*v,np.tan(np.pi/2*v)))
# ratios among shares: max
vals=np.array(list(shares.values())); print("max ratio among available shares %.1f (leptons need 206.8 and 3477)"%(vals.max()/vals.min()))
# powers: how many products of <=3 shares (exponents -3..3) fall within 0.1% of 206.77 or 16.817 (null for numerology)
import itertools
names=list(shares); hits=[]
for combo in itertools.combinations(range(len(names)),2):
    for ex in itertools.product(range(-6,7),repeat=2):
        v=np.prod([vals[c]**e for c,e in zip(combo,ex)])
        for tgt,nm in ((206.768,'mu/e'),(16.817,'tau/mu')):
            if abs(v/tgt-1)<1e-3: hits.append((nm,[(names[c],e) for c,e in zip(combo,ex)],v))
print("two-share power products within 0.1%% of lepton ratios: %d hits:"%len(hits)); [print("  ",h) for h in hits[:8]]
