import numpy as np, json
R={}
amp,delta=1.4142088885365627*0+1.414208888536563,0.2222247618945925
D0=1.0
s=amp/2*np.cos(delta); b=amp/2*np.sin(delta); d=D0-s
R['B_fit']=dict(amp_over_D0=amp,delta=delta,s=s,b=b,d=d,amp_over_sqrt2=amp/2**0.5,delta_minus_2_9=delta-2/9)
P=np.roll(np.eye(3),1,axis=0)
A3=1j*b*(P-P.T)
def star(A):
    # Hodge star on 4 indices (0..3): A*_{01}=A_{23}, A*_{23}=A_{01}, A*_{02}=-A_{13}, A*_{13}=-A_{02}, A*_{03}=A_{12}, A*_{12}=A_{03}
    S=np.zeros((4,4),dtype=complex)
    def put(i,j,v): S[i,j]=v; S[j,i]=-v
    put(0,1,A[2,3]); put(2,3,A[0,1]); put(0,2,-A[1,3]); put(1,3,-A[0,2]); put(0,3,A[1,2]); put(1,2,A[0,3])
    return S
rows=[]
for d4 in (3,10,100,1000):
    c=np.sqrt(s*d4)
    Ae=np.zeros((4,4),dtype=complex); Ae[:3,:3]=A3; Ae[:3,3]=c; Ae[3,:3]=-c
    Me=np.diag([d,d,d,d4])+Ae
    se=np.sort(np.linalg.svd(Me,compute_uv=False))
    # light three of lepton from exact 4x4 (masses = sigma^2 in the spine reading) vs Schur
    Au=star(Ae); Mu=np.diag([d,d,d,d4])+Au; su=np.sort(np.linalg.svd(Mu,compute_uv=False))
    Mu0=np.diag([d,d,d,d])+Au; su0=np.sort(np.linalg.svd(Mu0,compute_uv=False))
    rows.append(dict(d4=d4,c=float(c),lepton_4x4_sigma=[float(v) for v in se],lepton_light_sq_ratios=[float(se[1]**2/se[0]**2),float(se[2]**2/se[1]**2)],up_sigma=[float(v) for v in su],up_sq_ratios=[float(su[i+1]**2/su[i]**2) if su[i]>1e-12 else None for i in range(3)],up_sigma_d4=[float(v) for v in su0]))
R['B_predictions']=rows
for r in rows: print(r['d4'],'lep sigma',np.round(r['lepton_4x4_sigma'],4),'lep sq ratios',np.round(r['lepton_light_sq_ratios'],3),'| up sigma',np.round(r['up_sigma'],4),'up sq ratios',r['up_sq_ratios'])
# down = leptons with the same amounts: m_b:m_s:m_d = m_tau:m_mu:m_e
R['B_down_prediction']=dict(b_over_s=1776.93/105.6583755,s_over_d=105.6583755/0.51099895069,measured_b_over_s=4186/92.9,measured_s_over_d=92.9/4.70)
json.dump(R,open('p10.json','w'),indent=1)
# E8-only B: (s1,s1,s2,s2) only: with three charged leptons impossible: best, e.g. pairs
R2={'E8_only_B':'(sigma1,sigma1,sigma2,sigma2): two equal masses; no pair of charged leptons is equal (exact degeneracy from skew-symmetry)'}
