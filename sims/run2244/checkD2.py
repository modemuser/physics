"""Run 2244, D2: on a cross-sector state (no i shared inside the pair), does A's C-LINEAR reduced state see a phase
on one branch?  The C-linear part of rho_A is (rho_A - I rho_A I)/2; every C-linear reading sees only it."""
import sympy as sp
src = open("run.py").read()
exec(src.split("# ------------------------------------------------------------------ C")[0])
exec(src.split("# ------------------------------------------------------------------ D")[1].split("for sname, cm in")[0])
th = sp.symbols("theta", real=True)
for name, cm in (("CRY-2034's pair", psi), ("singlet", sing)):
    for lab, P in (("agree", P_ag), ("conj", P_cj), ("both", None)):
        v = emb(cm, P_ag) + emb(cm, P_cj) if P is None else emb(cm, P)
        rA = rhoA(v); rAc = sp.simplify((rA - I4 * rA * I4) / 2)
        Dth = sp.cos(th) * sp.diag(1, 1, 0, 0) + sp.sin(th) * I4 * sp.diag(1, 1, 0, 0) + sp.diag(0, 0, 1, 1)
        rA2 = sp.simplify(Dth * rA * Dth.T); rAc2 = sp.simplify((rA2 - I4 * rA2 * I4) / 2)
        print(f"{name}, {lab}: full rho_A sees the phase: {sp.simplify(rA2 - rA) != sp.zeros(4)};"
              f" C-linear part sees it: {sp.simplify(rAc2 - rAc) != sp.zeros(4)}")
# a far turn diag(u,1) made at B on the cross-sector state: does it change A's C-linear state? (no-signalling check)
v = emb(psi, P_ag) + emb(psi, P_cj)
for X in (phase_on(u),):
    w = K(sp.eye(4), X) * v
    print("far phase at B leaves rho_A:", sp.simplify(rhoA(w) - rhoA(v)) == sp.zeros(4))
# and: the cross-sector state with a phase on A, vs the same state with the phase made at B:
wA = K(DA, sp.eye(4)) * v; wB = K(sp.eye(4), DA) * v
print("phase made at A equals phase made at B on the cross-sector state:", sp.simplify(wA - wB) == sp.zeros(16, 1))
print("A's C-linear state after phase at A equals before:",
      sp.simplify(((rhoA(wA) - I4*rhoA(wA)*I4)/2) - ((rhoA(v) - I4*rhoA(v)*I4)/2)) == sp.zeros(4))
