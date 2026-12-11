"""run1678 b: what each of the 12 simple reflections of E12 does to matter roots n_i + e (links x E8 roots)."""
import sys; sys.path.insert(0,'<local-path>')
from lib import *
from collections import Counter
RES={}
Xroots=[(i,e) for i in range(4) for e in roots]
def vec(i,e): return nv[i]+emb(e)
# class of E8 root: M+ (copy c, member m), M- , H (60), G (40 D5, 12 SU4)
def cls(e):
    if e in copy_of: return ('M+',copy_of[e],mem_of[e])
    if neg(e) in copy_of: return ('M-',copy_of[neg(e)],mem_of[neg(e)])
    if osz[e]==60: return ('H',)
    return ('G',osz[e])
table={}
for k in range(12):
    img=Counter(); detail=Counter()
    for (i,e) in Xroots:
        w=refl12(k,vec(i,e)); c,ee=decomp(w)
        # in X?
        if sum(c)==1 and all(t in (0,1) for t in c):
            j=c.index(1); e8=tuple(ee)  # tower-order simple coords
            instay=True
            # E8 root from simple coords
            if e8 in isroot:
                cat='X'
                ci=cls(e); cj=cls(e8)
                key=('link %d->%d'%(i,j))
                kind=[]
                if i!=j: kind.append('link')
                if e!=e8:
                    if ci[0]=='M+' and cj[0]=='M+':
                        if ci[1]!=cj[1]: kind.append('copy')
                        if ci[2]!=cj[2]: kind.append('member')
                    else: kind.append('E8root')
                img[(cat,'+'.join(kind) or 'fixed')]+=1
            else: img[('notroot',)]+=1
        else:
            img[('out of X: link content '+str(sorted(c)) ,)]+=1
    table[k]=img
for k in range(12):
    print(k,NODE_NAME[k]); 
    for key,v in sorted(table[k].items(),key=lambda x:-x[1]): print('    ',key,v)
RES['table']={f'{k} {NODE_NAME[k]}':{str(a):b for a,b in table[k].items()} for k in range(12)}
# detail on M+ for alpha
print('--- alpha on M+ by link and copy')
k=7
det=Counter()
for i in range(4):
    for e in Mp:
        w=refl12(k,vec(i,e)); c,ee=decomp(w)
        ee=tuple(ee)
        tag='pureE8 root' if sum(c)==0 and ee in isroot else ('X' if sum(c)==1 and ee in isroot else 'link content '+str(c))
        if tag=='X': tag='X same?'+str(ee==e)
        det[(i,copy_of[e]+1,tag, str(c))]+=1
for key,v in sorted(det.items()): print(key,v)
RES['alpha_on_Mplus']={str(a):b for a,b in det.items()}
# which class does pure E8 image fall in
cc=Counter()
for e in Mp:
    if copy_of[e]==3:
        w=refl12(7,vec(0,e)); c,ee=decomp(w); ee=tuple(ee); cc[(c,cls(ee))]+=1
print('alpha(n1+e4) ->',cc)
RES['alpha_n1_copy4_image']={str(a):b for a,b in cc.items()}
# e.theta vs copy
RES['theta_dot_by_copy']={c:sorted(set(ip(e,theta) for e in Mp if copy_of[e]==c)) for c in range(4)}
print(RES['theta_dot_by_copy'])
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
