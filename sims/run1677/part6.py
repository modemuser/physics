import numpy as np, itertools, json
pairs=list(itertools.combinations(range(4),2))
# linear response of factorised pair counts P_ij = w_i w_j to link-resolved perturbation w_i = w(1+eta_i)
J=np.array([[1.0 if k in p else 0 for k in range(4)] for p in pairs])   # d P_ij / d eta (units w^2): eta_i + eta_j
print('rank of eta -> dP map:',np.linalg.matrix_rank(J))
ix={p:n for n,p in enumerate(pairs)}
opp=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
A1=np.ones(6)/np.sqrt(6)
S3=[]
for p,q2 in opp:
    vv=np.zeros(6); vv[ix[p]]=1; vv[ix[q2]]=1; S3.append(vv/np.sqrt(2))
E1=(S3[0]-S3[1])/np.sqrt(2); E2=(S3[0]+S3[1]-2*S3[2])/np.sqrt(6)
T2=[]
for p,q2 in opp:
    vv=np.zeros(6); vv[ix[p]]=1; vv[ix[q2]]=-1; T2.append(vv/np.sqrt(2))
Q=np.array([E1,E2])
print('E-component of the image of the linear map (should be 0):',np.abs(Q@J).max())
# second order: eta_i eta_j
rng=np.random.default_rng(0); eta=rng.normal(size=4)
dP2=np.array([eta[i]*eta[j] for i,j in pairs]); print('E content of eta_i eta_j for random eta:',Q@dP2)
json.dump({'rank_linear_map':int(np.linalg.matrix_rank(J)),'E_component_of_linear_image_max':float(np.abs(Q@J).max()),'E_content_second_order_random_eta':(Q@dP2).tolist()},open('<local-path>','w'),indent=1)
