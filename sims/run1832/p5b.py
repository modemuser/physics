from ringlib import *
M=lep(0.7,-0.3,{1:0.2,2:0.5,3:-0.4,4:0.1})
z=np.exp(2j*np.pi/5)
for m in range(5):
    P=sum(M[0,k]*z**(m*k) for k in range(5)); Q=sum(M[0,5+k]*z**(m*k) for k in range(5))
    print(m, abs(P),abs(Q), np.hypot(abs(P),abs(Q)))
# covariance check
S=np.zeros((5,5)); 
for a in range(5):
    for k in range(5):
        pass
print(np.allclose(np.roll(M[:, :5],1,axis=0)[:,:], np.roll(M[:, :5],1,axis=1)), np.allclose(np.roll(M[:, 5:],1,axis=0), np.roll(M[:, 5:],1,axis=1)))
