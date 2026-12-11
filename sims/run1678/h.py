import numpy as np, math, json
RES={}
def amps(a,phi,c=1.0,sym=0.0):
    # M = a e^{i phi} + (c + sym)P + (-c + sym)P^-1 ; sym = symmetric hop part (not available in E8 or neutral E12)
    lam=[a*np.exp(1j*phi)+(c+sym)*np.exp(2j*math.pi*n/3)+(-c+sym)*np.exp(-2j*math.pi*n/3) for n in range(3)]
    return np.abs(np.array(lam))
def Q(s): m=s**2; return m.sum()/(np.sqrt(m).sum())**2
best=(0,None)
A=np.concatenate([np.linspace(0,10,501),np.linspace(10,200,200)])
P=np.linspace(0,2*math.pi,721)
mx=0;arg=None
for a in A:
    for p in P:
        s=amps(a,p)
        if s.min()<1e-12 and s.max()<1e-12: continue
        q=Q(s)
        if q>mx: mx=q;arg=(a,p)
print('max Q (sqrt m = amp) over skew+complex diagonal:',mx,arg)
RES['maxQ_skew_plus_complex_diag']=[mx,arg]
mx2=0
for a in A:
    for p in P:
        s=amps(a,p); 
        q=s.sum()/np.sqrt(s).sum()**2
        if q>mx2: mx2=q;arg2=(a,p)
print('max Q (m = amp):',mx2,arg2)
RES['maxQ_m_is_amp']=[mx2,arg2]
# with a symmetric hop s: b = sym + i c_skew -> in Brannen form |b|/a, delta: tan(delta)=skew/sym
# what symmetric part is needed for delta=2/9 with r=1/sqrt2: b=|b|e^{i delta}; amplitude row: M = a + bP + conj(b)P^-1 where with skew part c: b=sym + c ... here P coefficient (c+sym), P^-1 coefficient (-c+sym): to be hermitian need rotate by i.
# Use Hermitian form i*skew : H = a + (sym' + i c)P + (sym' - i c)P^-1 -> b = sym' + i c, delta=atan2(c,sym')
d=2/9; 
print('tan(2/9)=',math.tan(d),' skew/symmetric hop ratio needed:',math.tan(d),'  sym/skew =',1/math.tan(d))
RES['sym_over_skew_for_2_9']=1/math.tan(d)
# with |b|=a/sqrt2: skew c = a/sqrt2 sin d, sym = a/sqrt2 cos d
for a in [1.0]:
    print('a=1: skew hop',a/math.sqrt(2)*math.sin(d),' sym hop',a/math.sqrt(2)*math.cos(d))
# check: Hermitian skew-based circulant with sym hop gives Brannen at delta
def hb(a,sym,c):
    lam=[a+2*sym*math.cos(2*math.pi*n/3)-2*c*math.sin(2*math.pi*n/3) for n in range(3)]  # b=sym+ i c: a+ b w^n + conj(b) w^-n = a + 2 Re(b w^n)
    return lam
lam=hb(1.0,1/math.sqrt(2)*math.cos(d),1/math.sqrt(2)*math.sin(d)); print(lam)
m=np.sort(np.array(lam)**2); print('mu/e',m[1]/m[0],'tau/mu',m[2]/m[1])
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
