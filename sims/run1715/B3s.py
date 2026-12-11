from B3 import *
g=float(sys.argv[1]); K=float(sys.argv[2]); sc=float(sys.argv[3]); M=int(sys.argv[4])
out,pair=window_scan(g,K,[0,0,1],0.5,M=M,epss=(0.02*sc,0.01*sc,0.005*sc),win=1.2,nphi=150)
print('g',g,'K',K,'eps scale',sc,'M',M)
for p,v in out[:4]: print('  phi=%+.5f phi/cK=%+.3f sigma %.4f %.4f %.4f ratios %.2f %.2f'%(p,p/(c*K),v[0],v[1],v[2],v[1]/v[0],v[2]/v[1]))
