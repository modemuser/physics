import sys; sys.path.insert(0,'<local-path>')
import pickle, numpy as np
from lib import *
res=pickle.load(open('inter.pkl','rb'))
def norm(X):
    X=X/np.linalg.norm(X)*np.sqrt(8)
    # fix phase
    i=np.argmax(np.abs(X)); X=X*np.exp(-1j*np.angle(X.flat[i])); return X
for key in [('+','Vinv',False),('-','V',False),('+','Vinv',True),('-','V',True)]:
    X=norm(res[key][0]); print(key,'unitary err',np.abs(X@X.conj().T-np.eye(8)).max(),'real?',np.abs(X.imag).max())
    print(np.round(X.real,3))
    print(' sym?',np.abs(X-X.T).max(),' X^2=',np.abs(X@X-np.eye(8)).max(), np.abs(X@X+np.eye(8)).max())
    print(' commute w Rev',np.abs(X@Rev-Rev@X).max(),' w S8',np.abs(X@S8-S8@X).max(),' w TZ',np.abs(X@TZ-TZ@X).max())
