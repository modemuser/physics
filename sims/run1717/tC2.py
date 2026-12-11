import numpy as np, json
# Holonomy of the meeting plane (tangent plane of S^2 at n, = triplet minus n) carried round x -> y -> z -> x
def arc(a,b,N):
    ang=np.arccos(np.clip(a@b,-1,1)); t=np.linspace(0,1,N,endpoint=False)
    return [ (np.sin((1-s)*ang)*a+np.sin(s*ang)*b)/np.sin(ang) for s in t]
x,y,z=np.eye(3)
out={}
for N in (1,2,4,16,256,4096):
    pts=arc(x,y,N)+arc(y,z,N)+arc(z,x,N)+[x]
    # frame at x: e1=y,e2=z ; transport by projection on successive tangent planes
    F=np.array([y,z]).T   # 3x2
    F0=F.copy()
    for n in pts[1:]:
        Q=np.eye(3)-np.outer(n,n); F=Q@F
        # Gram-Schmidt (polar) to keep orthonormal
        U,s,Vh=np.linalg.svd(F,full_matrices=False); F=U@Vh
    M=F0.T@F      # 2x2 holonomy in the basis (y,z) of the tangent plane at x
    ang=np.arctan2(M[1,0],M[0,0]); out[N]=dict(det=float(np.linalg.det(M)),angle=float(ang),singular=np.linalg.svd(M,compute_uv=False).tolist())
    print('N per edge',N,'holonomy matrix',np.round(M,5).tolist(),'det',round(np.linalg.det(M),6),'rotation angle',round(ang,6),' pi/2 =',round(np.pi/2,6))
# the vertex-only Wilson loop (projectors at x,y,z only): rank
Qx,Qy,Qz=[np.eye(3)-np.outer(v,v) for v in (x,y,z)]
print('vertex-only product Q_x Q_z Q_y Q_x:',np.round(Qx@Qz@Qy@Qx,6).tolist())
# coin plane span{w, R_n w}: frame (w, n): transport of the frame by projection along the same path: holonomy
for N in (4,256):
    pts=arc(x,y,N)+arc(y,z,N)+arc(z,x,N)+[x]
    w=np.array([1.,0,0,0]); 
    def plane(n): return np.array([w,np.r_[0,n]]).T   # 4x2 in frame-1 coordinates: span{1,n}
    F=plane(x); F0=F.copy()
    for n in pts[1:]:
        B=plane(n); P=B@B.T; F=P@F; U,s,Vh=np.linalg.svd(F,full_matrices=False); F=U@Vh
    M=F0.T@F; print('coin plane span{w,R_n w}: holonomy',np.round(M,5).tolist())
# solid angle of octant
print('octant solid angle',4*np.pi/8)
json.dump(out,open('tC2_results.json','w'),indent=1)
