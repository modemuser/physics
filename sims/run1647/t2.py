import sys; sys.path.insert(0,'<local-path>')
from analysis import *
np.set_printoptions(precision=4,suppress=True,linewidth=160)
U0,out=effective(lambda k: Gall(k)@S8)
print("OLD tick: U0 phases groups:",[(round(p,4),V.shape[1]) for p,V,B in out])
for p,V,B in out:
    q=Jblock(V,B); cm=curl_measure(q)
    print(" phase %.4f dim %d"%(p,V.shape[1]),{k:(round(v['sym'],4),round(v['anti'],4)) for k,v in cm.items()})
