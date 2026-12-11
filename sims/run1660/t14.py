import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t9 import matrix
N=120; m0=0.25; w=10.0
mx=np.zeros(N); a=N//2-int(w); b=N//2+int(w); mx[a:b]=m0
M=matrix(mx); ev,vec=np.linalg.eig(M); E=-np.angle(ev)
W=(abs(vec.reshape(16,N,-1))**2).sum(0); inb=W[a:b].sum(0)
flat=[i for i in range(len(E)) if min(abs(E[i]-f) for f in (0,m0,-m0,np.pi,np.pi-m0,-np.pi+m0))<1e-6]
print('total states',len(E),'at flat values (0,+-m0,..):',len(flat))
cand=[i for i in range(len(E)) if i not in flat and inb[i]>0.5]
print('non-flat states with >50% weight in bump:',len(cand))
Ec=sorted(((E[i],inb[i]) for i in cand))
print('their E (spin-1/2 branch |E|<1.2) and in-bump weight:',[(round(e,4),round(x,2)) for e,x in Ec if abs(e)<1.2][:40])
# compare: is any such E in the massless-sea continuum? level spacing of the ring: continuum k = 4 pi j/N ; E=k/2
print('ring continuum spacing in E at massless sea: pi*2/N*... =',2*np.pi/N)
# the bump-confined (omega>m0 inside) levels: count weight>0.5 for E>m0
print('count with E in (m0,1.2) and weight>0.5:',sum(1 for e,x in Ec if m0<e<1.2),' with |E|<m0:',sum(1 for e,x in Ec if abs(e)<m0))
json.dump(dict(nflat=len(flat),ncand=len(cand),E=[(float(e),float(x)) for e,x in Ec]),open('t14.json','w'))
