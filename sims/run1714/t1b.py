from lib14 import *
rng=np.random.default_rng(5)
k=rng.uniform(-3,3,3); c=np.cos(k/2); s=np.sin(k/2)
A=Astar(k); q=A[:,0]   # left mult by q applied to 1 = q
print('q numeric',q); C=c.prod(); S=s.prod(); print('C,S',C,S,'C+S',C+S)
V1=-np.array([c[1]*c[2]*s[0], c[0]*c[2]*s[1], c[0]*c[1]*s[2]])
V2=np.array([-c[0]*s[1]*s[2], c[1]*s[0]*s[2], -c[2]*s[0]*s[1]])
print('pred vec',V1+V2)
B=Astar(-k).T; p=B[:,0]; print('p numeric',p)
