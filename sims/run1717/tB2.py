src=open('tB1.py').read().split("out={}")[0]; exec(src)
out={}
for hops in ((0,1,2),(2,1,0)):
  for label in ('fwd',):
    for d in range(3):
        nm='IIb %s %s d%d'%(''.join('xyz'[a] for a in hops),label,d)
        out[nm]=analyse(nm,(lambda hops,label,d:(lambda k:TIIb(k,hops,d,label)))(hops,label,d))
json.dump(out,open('tB2_results.json','w'),indent=1,default=str)
# IIa structure: antisym block = left mult by F_zF_yF_x ; sym block left mult by unit quaternion
k=np.random.default_rng(3).uniform(-2,2,3)
T=TII(k,(0,1,2),1)
sym=np.kron(np.array([[1],[1]])/np.sqrt(2),E); asym=np.kron(np.array([[1],[-1]])/np.sqrt(2),E)
A=Astar(k)
print('antisym block = F_zF_yF_x:',abs(asym.T@T@asym-A).max())
Ts=sym.T@T@sym
# is Ts a left multiplication? commutes with all right mults
print('sym block commutes with right turns:',max(abs(Ts@Rr[a]-Rr[a]@Ts).max() for a in range(3)),' antisym:',max(abs(A@Rr[a]-Rr[a]@A).max() for a in range(3)))
print('Re parts (trace/4): sym',np.trace(Ts)/4,' antisym',np.trace(A)/4,' C-S',np.prod(np.cos(k/2))-np.prod(np.sin(k/2)),' C+S',np.prod(np.cos(k/2))+np.prod(np.sin(k/2)))
print('cross blocks sym<->antisym',abs(sym.T@T@asym).max())
