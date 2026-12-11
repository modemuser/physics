import importlib.util as _u
_s=_u.spec_from_file_location('c41','<local-path>');_m=_u.module_from_spec(_s);_s.loader.exec_module(_m)
globals().update({k:v for k,v in vars(_m).items() if not k.startswith('__')})
from fractions import Fraction as Fr
def word(q,r=None):
    q=Fr(q); r=q.denominator if r is None else r
    return [ (((n+1)*q.numerator)//q.denominator-(n*q.numerator)//q.denominator) for n in range(r)]
