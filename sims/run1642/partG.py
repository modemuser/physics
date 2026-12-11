import numpy as np, json
# all Q_M-null vectors k in Z^4 (sum k^2 = (sum k)^2), count by |t|; t>0 and t<0 symmetric
res={}
for T in [1,2,3,4,5,6,8,12,16,24,32,48,64]:
    B=T+1
    r=np.arange(-B,B+1,dtype=np.int64)
    k1,k2,k3=np.meshgrid(r,r,r,indexing='ij')
    k4=T-k1-k2-k3
    ok=(k1*k1+k2*k2+k3*k3+k4*k4==T*T)
    res[T]=int(ok.sum())
print("null vectors with t=+T:",res)
cum={}; c=1  # zero vector
tot=1
for T in sorted(res):
    pass
# cumulative need every T: compute counts for all T<=64
allc=[]
for T in range(1,65):
    B=T+1; r=np.arange(-B,B+1,dtype=np.int64)
    k1,k2,k3=np.meshgrid(r,r,r,indexing='ij'); k4=T-k1-k2-k3
    allc.append(int(((k1*k1+k2*k2+k3*k3+k4*k4)==T*T).sum()))
cumN=np.cumsum(allc)*2  # both signs; t=0: only zero vector (null with t=0 => dx=0) plus 1
out={T:int(cumN[T-1]+1) for T in [2,4,8,16,32,64]}
print("cumulative N_null(|t|<=T) (t=0 only the zero vector counted):",out, "ratio N/T^2:",{T:round(v/T**2,3) for T,v in out.items()})
json.dump({'by_t':res,'cum':out,'all_counts':allc},open('<local-path>','w'))
