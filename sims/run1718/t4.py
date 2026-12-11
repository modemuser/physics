exec(open('t3.py').read().split("rows2=")[0])
inv=np.linalg.inv
def Pp1(k): return Pstep(k,H1[0],H1[1],1)[0]
def Pp2(k): return Pstep(k,H2[0],H2[1],-1)[0]
z=np.zeros(3)
opts={'P1 W = W P2':lambda k:eqs(Pp1(k),Pp2(-k)),
      'P1 W = W P2^-1':lambda k:eqs(Pp1(k),inv(Pp2(-k))),
      'P1^-1 W = W P2':lambda k:eqs(inv(Pp1(k)),Pp2(-k))}
for nm,f in opts.items():
    for lab,ks in (('rest',[z]),('axis',[np.array([q]*3) for q in (0,.2,.5,-.4)])):
        M=np.vstack(rows+[f(k) for k in ks]); Nn=null_space(M,rcond=1e-9)
        print(nm,lab,'null dim',Nn.shape[1])
# how well does a random W of N satisfy X P X = P^-1 at rest: min over N of ||P1 W - W P2^-1|| 
