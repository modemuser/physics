# B2: transverse relative momentum: w(k1)+w(k2) - w_s(K) against q^2/K for k1 = (q,0,K/2), k2 = (-q,0,K/2)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib25 import *
for K in (0.2,0.4,0.8):
    for q in (0.01,0.03,0.1):
        k1=np.array([q,0,K/2]); k2=np.array([-q,0,K/2]); d=th(k1)+th(k2)-oms(np.array([0,0,K]))
        print('K=%.1f q=%.2f  w-w_s = %.3e  q^2/K = %.3e  ratio %.4f'%(K,q,d,q*q/K,d*K/q**2))
