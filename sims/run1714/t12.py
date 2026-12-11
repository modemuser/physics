from lib14 import *
import json
one=np.array([1.,0,0,0]); ns=[np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1)]]
Sc=[coin(n,u=one) for n in ns]
def prod3(k): 
    M=np.eye(8)
    for i in (0,1,2): M=tick(k,Sc[i])@M
    return M
eps=1e-6; H=[]
for a in range(3):
    e=np.zeros(3); e[a]=eps; H.append(1j*(prod3(e)-prod3(-e))/(2*eps))   # V ~ 1 - i H k  => H = i dV/dk
H=[ (h+h.conj().T)/2 for h in H]
out={}
out['Hermitian parts: antiHermitian residual']=float(max(abs(1j*(prod3(np.eye(3)[a]*eps)-prod3(-np.eye(3)[a]*eps))/(2*eps)-H[a]).max() for a in range(3)))
out['eigs of H_x']=np.round(np.sort(np.linalg.eigvalsh(H[0])),5).tolist()
com=H[0]@H[1]-H[1]@H[0]
out['[H_x,H_y] - i H_z']=float(abs(com-1j*H[2]).max()); out['[H_x,H_y] + i H_z']=float(abs(com+1j*H[2]).max())
out['[H_x,H_y]']=float(abs(com).max())
cas=sum(h@h for h in H); out['Casimir eigenvalues sum H_a^2']=np.round(np.sort(np.linalg.eigvalsh(cas)),5).tolist()
out['spin-3/2 Casimir = 15/4 =3.75; spin1/2: 0.75']=None
json.dump(out,open('t12_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)
