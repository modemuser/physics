from common import *
print(len(higgs))
for v in higgs[:8]: print(v,room(v),forces(v),Q3(v),Y6(v),T2(v))
Mp=[v for v in roots if matter(v)]
print(len(Mp))
for v in Mp[:6]: print(v,room(v),forces(v))
