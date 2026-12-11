import sys, json
sys.path.insert(0,'<local-path>')
src=open('<local-path>').read().split("# --- the spectrum of V* does not depend")[0]
exec(src)
res={}
res['||[Q,P]|| for the controlled-gate Q']=float(abs(Q@P-P@Q).max())
cm=[float(abs(q@P-P@q).max()) for q in Qa]
res['over the 128 Clifford-gauge Q: min ||[Q,P]||']=min(cm); res['number commuting with P']=int(sum(c<1e-9 for c in cm))
# Q vs P: are all Q' conjugate to each other by Clifford elements commuting with the net's group? number of Q' with Q'^-1 = conj?
# tables: print the 16 tables' action on the three M_y,S_y,E_y (does Q' cycle a Klein group?)
kl=0
for q in Qa:
    t=table(q,['Mx','My','Mz','Sx','Sy','Sz','Mx*Sx','My*Sy','Mz*Sz'])
    # does some axis triple get cycled within itself?
    for a in 'xyz':
        trip={'M'+a,'S'+a,'M%s*S%s'%(a,a)}
        if all(t[k][0] in trip for k in trip): kl+=1; break
res['number of the 128 Q that cycle one axis triple {M_a,S_a,E_a} within itself']=kl
# which axes: for controlled-gate Q
res['axis triples cycled by Q (controlled gate)']=[a for a in 'xyz' if all(table(Q,['M'+a,'S'+a,'M%s*S%s'%(a,a)])[k][0] in {'M'+a,'S'+a,'M%s*S%s'%(a,a)} for k in ['M'+a,'S'+a,'M%s*S%s'%(a,a)])]
json.dump(res,open('<local-path>','w'),indent=1)
print(res)
