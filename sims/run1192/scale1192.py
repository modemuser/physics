import numpy as np, math
def returns(lam, ns=(64,128,256)):
    out=[]
    for n in ns:
        q=(np.arange(n)+0.5)*math.pi/n; c=np.cos(q); c2=np.cos(2*q)
        tot=0.0
        for i in range(n):                         # one slab at a time, to keep memory small
            tot+=np.sum(1.0/(1.0-lam(c[i],c[None,:,None],c[None,None,:],c2[i],c2[None,:,None],c2[None,None,:])))
        out.append(tot/n**3)
    return out, 2*out[-1]-out[-2]
def scale(name, lam, sigma2, density):
    grids,G0=returns(lam)
    h1=1/(2*G0)                                   # heat of the smallest wall (run 1168)
    far=4*h1/(2*math.pi*sigma2*density)           # far mass: 4 x heat x the hop's far field 1/(2 pi sigma^2 density r)
    g=far/(math.pi/2)                             # Newton's constant in cells: far mass over a quarter turn
    print("%-34s returns %s -> %.5f ; far mass per heat %.4f ; far mass %.4f cells ; g = %.4f ; cell = %.4f Planck lengths ; nats on a flat square %.3f"
          %(name,["%.5f"%x for x in grids],G0,far/h1,far,g,1/math.sqrt(g),1/(4*g)))
    return G0,g
# eight links (the run's lattice): check against Watson's number and 1.3110
scale("eight corner links", lambda a,b,c,a2,b2,c2: a*b*c, 1.0, 0.25)
print("   Watson's number %.5f ; 8/pi = %.4f"%(math.gamma(0.25)**4/(4*math.pi**3), 8/math.pi))
# the crystal's fourteen: eight corners (2/22 each) and six links two cells along an axis (1/22 each)
scale("fourteen, long axis links, 2:1", lambda a,b,c,a2,b2,c2: (8/11)*a*b*c+(1/11)*(a2+b2+c2), 12/11, 0.25)
# fourteen with short axis links counted 8 to 1 (all whole-number places are cells)
scale("fourteen, short axis links, 8:1", lambda a,b,c,a2,b2,c2: (1/7)*a*b*c+(2/7)*(a+b+c), 3/7, 1.0)
