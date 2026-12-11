from lib import *
for nu in [0.05,0.1,0.3,1.0]:
    e=ev(Vnu([0,0,0],nu)); print(nu,e, e/nu)
    print('  net',ev(Nnu([0,0,0],nu)))
