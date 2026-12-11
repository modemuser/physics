# Chi that sit on lines: each line k has a fixed unit direction m_k and two amounts, forward f_k and
# back b_k. Its chi is (t; x) = (f + b; (f - b) m). Links among the lines' chi: det of the difference.
# Meetings: t_a t_b - x_a.x_b. How many are free (rank of their slopes in the 2n amounts)?
import numpy as np, itertools
rng=np.random.default_rng(1194)
def chi(F,B,M): return np.concatenate([(F+B)[:,None],(F-B)[:,None]*M],axis=1)
def readings(F,B,M,kind):
    P=chi(F,B,M); out=[]
    for a,b in itertools.combinations(range(len(F)),2):
        if kind=="link": d=P[a]-P[b]; out.append(d[0]**2-np.sum(d[1:]**2))
        else: out.append(P[a,0]*P[b,0]-np.sum(P[a,1:]*P[b,1:]))
    return np.array(out)
def rank(M,kind):
    n=len(M); F=rng.uniform(0.3,1.0,n); B=rng.uniform(0.3,1.0,n); h=1e-6; J=np.zeros((n*(n-1)//2,2*n))
    for k in range(n):
        for j,(dF,dB) in enumerate(((h,0),(0,h))):
            e=np.zeros(n); e[k]=1
            J[:,2*k+j]=(readings(F+dF*e,B+dB*e,M,kind)-readings(F-dF*e,B-dB*e,M,kind))/(2*h)
    s=np.linalg.svd(J,compute_uv=False); return int(np.sum(s>1e-7*s[0]))
def unit(v): v=np.array(v,float); return v/np.linalg.norm(v)
print("lines in general directions:")
for n in range(2,9):
    M=np.array([unit(rng.normal(size=3)) for _ in range(n)])
    print("  n = %d lines: %2d amounts, %2d links among their chi; free links %2d; free meetings %2d"%(n,2*n,n*(n-1)//2,rank(M,"link"),rank(M,"meet")))
nets={"the lattice's four lines (eight corner links)":[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)],
      "three lines along the axes (six links)":[(1,0,0),(0,1,0),(0,0,1)],
      "six lines (twelve links, face diagonals)":[(1,1,0),(1,-1,0),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1)],
      "the fourteen links' seven lines":[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1),(1,0,0),(0,1,0),(0,0,1)]}
print("named nets:")
for name,dirs in nets.items():
    M=np.array([unit(d) for d in dirs]); n=len(M)
    print("  %-46s %2d amounts, %2d links; free links %2d; free meetings %2d"%(name+":",2*n,n*(n-1)//2,rank(M,"link"),rank(M,"meet")))
