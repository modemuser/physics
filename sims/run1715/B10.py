from libB import *
S4=frame12(); K=0.1
ka=np.array([0,0,K/2]); kb=ka
for mu in (0.0,0.3,0.9):
    la,Za=schur_all(S4,ka,[mu]); lb,Zb=schur_all(S4,kb,[-mu])
    pa=np.sort(np.angle(la[0])); pb=np.sort(np.angle(lb[0]))
    ph=np.sort(np.angle((la[0][:,None]*lb[0][None,:]).ravel()))
    near=ph[(ph>-0.12)&(ph<-0.08)]
    print('mu',mu,'single phases a:',np.round(pa,4),' pair phases within [-0.12,-0.08]:',np.round(near,5))
