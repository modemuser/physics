import sympy as sp
tau = 2*sp.pi/30
EM = sp.I*tau/(1 - sp.exp(-sp.I*tau)); EMform = (tau/2)/sp.sin(tau/2)*sp.exp(sp.I*tau/2)
ca = (1 - sp.exp(-sp.I*tau))/(tau*sp.sqrt(12)); caform = 2*sp.sin(sp.pi/30)/(tau*sp.sqrt(12))*sp.exp(sp.I*(sp.pi/2 - sp.pi/30))
m1 = sp.integrate(sp.exp(-sp.I*tau*sp.Symbol('u', real=True)), (sp.Symbol('u', real=True), 0, 1))
print("|EM - (tau/2)/sin(tau/2) e^{i tau/2}| at 50 digits:", sp.N(sp.Abs(EM - EMform), 50))
print("|c_a - 2 sin(pi/30)/(tau sqrt12) e^{i(pi/2-pi/30)}| at 50 digits:", sp.N(sp.Abs(ca - caform), 50))
print("|c_a - (i/sqrt12) <e^{-i tau u}>| (run 1786's 3d) at 50 digits:", sp.N(sp.Abs(ca - sp.I/sp.sqrt(12)*m1), 50))
print("by hand: 1 - e^{-i t} = e^{-i t/2}(e^{i t/2} - e^{-i t/2}) = 2 i sin(t/2) e^{-i t/2} = 2 sin(t/2) e^{i(pi/2 - t/2)}")
