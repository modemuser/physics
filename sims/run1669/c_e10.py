import numpy as np, json
def cartan(n):
    C=2*np.eye(n)
    edges=[(0,2)]+[(i,i+1) for i in range(2,n-1)]+[(1,3)]  # nodes 1..n Bourbaki: 1-3-4-5.., 2-4
    for a,b in edges: C[a,b]=C[b,a]=-1
    return C
out={}
for n in range(8,13):
    C=cartan(n); d=np.linalg.det(C); sg=np.sign(np.linalg.eigvalsh(C)); 
    if abs(d)>1e-9:
        a=np.linalg.solve(C,np.ones(n)); h2=float(np.ones(n)@a)
    else: h2=None
    out[f'E{n}']={'det':round(float(d),6),'signature(+,-)':(int((sg>0).sum()),int((sg<0).sum())),'rho2':h2,'rho_coeffs':None if h2 is None else [round(float(x),6) for x in a]}
    print(n,out[f'E{n}']['det'],out[f'E{n}']['signature(+,-)'],h2)
# complement of E8 in E12 : rank 4 lattice, Gram 1-J (four null links)
G=np.eye(4)-np.ones((4,4)); out['complement_gram_1-J']={'det':float(np.linalg.det(G)),'eig':[float(x) for x in np.linalg.eigvalsh(G)]}
# E12 det check: determinant of orth complement = det E12 / det E8 with E8 unimodular
# Vinberg-type reflectivity for the (3,1) complement: not done.
json.dump(out,open('results_c.json','w'),indent=1)
print(out['complement_gram_1-J'])
