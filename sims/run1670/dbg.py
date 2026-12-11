exec(open('<local-path>').read().split("# ---- crossing only")[0])
Wo=orig_frame(); Wl=Lframe()
G_=np.zeros((N*8,N*8),complex)
for i,(v,w) in enumerate(arcs):
    G_[i*8:(i+1)*8,i*8:(i+1)*8]=np.eye(8) if sd[v]==1 else T1.T
print('Gamma Wo Gamma^-1 - Wl:',np.abs(G_@Wo@np.linalg.inv(G_)-Wl).max())
print('unitary',np.abs(Wo.conj().T@Wo-np.eye(N*8)).max(),np.abs(Wl.conj().T@Wl-np.eye(N*8)).max())
a=np.linalg.eigvals(Wo); b=np.linalg.eigvals(Wl)
# multiset distance
used=set(); m=0
for x in a:
    d=np.abs(b-x); 
    for u in used: d[u]=9
    i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
print('multiset dev',m)
print('T1^T VR T1 + VL^-1 dev',np.abs(T1.T@VRk@T1-np.linalg.inv(VLk)).max())
