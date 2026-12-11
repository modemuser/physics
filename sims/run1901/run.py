# run 1901: dictionary between the machine's whole counts (L_1..L_4, t) and the observer's (T, x, v, own time)
import os, sys, json, itertools, math
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(D, "out.txt"), "w")
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n")
R = {}
# ---- 1. dictionary, exact
eps = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])   # s_i = eps_i/2 (cube sides)
S = eps/2
G = np.ones((4,4)) - np.ones((4,4)) - (np.eye(4)-np.ones((4,4)))*0  # placeholder
G = np.eye(4) - np.ones((4,4))                                      # <n_i,n_j>: 0 on diag, -1 off diag
# link vectors in M = (T; x): n_i = (1; s_i). Check Gram in form Q_E = |x|^2 - 3/4 T^2
N = np.hstack([np.ones((4,1)), S])
Qm = np.diag([-0.75, 1, 1, 1])
say("Gram from n_i=(1;s_i) with Q_E=|x|^2-(3/4)T^2:", np.allclose(N@Qm@N.T, G))
say("Q(a) = a^T(1-J)a = sum a_i^2 - T^2 = 2 sum_{i<j}(-a_i a_j)... integer; T=sum a_i; x=sum a_i s_i")
# change of coordinates, rows: T', x, y, z with T' = (sqrt3/2) T so that Q = |x|^2 - T'^2 = -(T'^2 - x^2 - y^2 - z^2)
C = np.vstack([np.sqrt(3)/2*np.ones(4), S.T])
say("4x4 change a -> (T', x, y, z):\n", np.round(C, 4))
say("C^T diag(-1,1,1,1) C == 1-J :", np.allclose(C.T@np.diag([-1,1,1,1])@C, np.eye(4)-np.ones((4,4))))
say("Signature: (T'^2 - x^2 - y^2 - z^2) = -Q = T^2 - sum a^2 = 2 e2(a): the TIME sign is + in -Q, i.e. Q has signature (3,1) (space +, time -), as G12.")
say("x = 0 iff a_1=a_2=a_3=a_4 (sum s_i=0, any three s_i independent): at rest <=> equal counts on the four links, T = 4k.")
# ---- 2. enumerate S1 patterns
R['S1'] = {}
def S1(Pmax=8):
    rows = []
    for P in range(1, Pmax+1):
        # parts: e empties, f_j, b_j j=1..4
        def comp(n, k):
            if k == 1: yield (n,); return
            for i in range(n+1):
                for r in comp(n-i, k-1): yield (i,)+r
        for c in comp(P, 9):
            e, f, b = c[0], np.array(c[1:5]), np.array(c[5:9])
            a = f - b; T = int(a.sum()); s2 = int((a*a).sum())
            x2 = Fr(4*s2 - T*T, 4)   # |x|^2 = sum a^2 - T^2/4
            rows.append((P, e, int(f.sum()), int(b.sum()), tuple(int(v) for v in a), T, s2, x2))
    return rows
rows = S1(8)
say("S1 patterns (one link a tick, empty allowed) enumerated, P<=8:", len(rows))
# max speed overall, and with T=0, and null
best_all = max(math.sqrt(r[7])/r[0] for r in rows)
best_T0 = max((math.sqrt(r[7])/r[0] for r in rows if r[5]==0), default=0)
say("S1 max |x|/t overall:", best_all, "(sqrt3/2 =", math.sqrt(3)/2, ")")
b0 = [r for r in rows if r[5]==0 and math.sqrt(r[7])/r[0] >= best_T0-1e-12][0]
say("S1 max |x|/t with T=0 (net zero lattice time):", best_T0, " 1/sqrt2 =", 1/math.sqrt(2), " pattern net", b0[4], "P", b0[0])
R['S1']['max_v']=best_all; R['S1']['max_v_T0']=best_T0
# T=0 and Q: Q = |x|^2 - 3/4 T^2 = |x|^2 >0 : spacelike
# null displacements: Q=0 <=> sum a^2 = T^2 <=> sum_{i<j} a_i a_j = 0
nulls = set()
for r in rows:
    a = r[4]
    if sum(v*v for v in a) == r[5]**2 and any(a): nulls.add(a)
pure = [a for a in nulls if sum(1 for v in a if v)==1]
nonpure = sorted([a for a in nulls if sum(1 for v in a if v)>1])
say("S1 null displacements (Q=0), count:", len(nulls), "pure single-link:", len(pure), "mixed examples:", nonpure[:6])
R['S1']['null_mixed_examples']=nonpure[:6]
# the 1679 zigzag
a=(1,1,-1,-1); say("zigzag +e1+e2-e3-e4 over 4 ticks: T=0, |x|/t =", math.sqrt(sum(v*v for v in a)-0)/4, " (Q>0: spacelike in E12's form)")
# forward and back on one link: net 0
say("forward then back on one link: a=0, T=0, x=0: the zero vector: no own time, no displacement.")
# ---- 3/4 own time and hinge tests
# own time: interval sigma = sqrt(-Q) = sqrt(T^2 - sum a^2) (whole number 2e2 under root); tau=T/t; v=|x|/t
pts = []
for r in rows:
    P,e,F,B,a,T,s2,x2 = r
    q = T*T - s2                          # -Q
    pts.append(dict(P=P,e=e,F=F,B=B,a=a,T=T,tau=T/P,v=math.sqrt(x2)/P,minusQ=q))
# (i) is (T/t, v) on a curve? invariant v^2 - (3/4) tau^2 = Q/P^2 spread
tl = [p for p in pts if p['minusQ']>0 and p['T']>0]
say("time-like patterns (-Q>0):", len(tl), "of", len(pts))
inv = np.array([p['minusQ']/p['P']**2 for p in tl])
say("  -Q/t^2 = (3/4)(T/t)^2 - v^2 ranges", inv.min(), inv.max(), "(not constant: no circle/hyperbola in (T/t, v) with t the tick)")
# distinct (tau, v^2) pairs for P=8 summary
pairs = sorted(set((round(p['tau'],4), round(p['v'],4)) for p in pts if p['P']==8))
say("  distinct (T/t, v) pairs at P=8:", len(pairs))
# boundary: for given tau, max v : table
tbl = {}
for p in pts:
    key = round(p['tau'],3); tbl[key] = max(tbl.get(key,0), p['v'])
say("  tau = T/t : max v (observer's cube sides per tick)  [boundary of the occupied region]")
for k in sorted(tbl):
    if k in (-1.0,-0.5,0.0,0.25,0.5,0.75,1.0): say("   ", k, round(tbl[k],4))
# is the boundary v_max(tau) = sqrt(3 - tau^2 ... )? one link per tick: sum a^2 max given T and |a|_1<=t
# Max sum a^2 s.t. |a|_1<=1, sum a = tau: put (1+tau)/2 on one link, -(1-tau)/2 on another: sum a^2=((1+tau)^2+(1-tau)^2)/4=(1+tau^2)/2
# v^2 = (1+tau^2)/2 - tau^2/4 = 1/2 + tau^2/4 : a hyperbola-like (not circle) boundary
chk = max(abs(tbl[k]**2-(0.5+k*k/4)) for k in tbl if abs(k)<=1 and abs(k*8-round(k*8))<1e-9)
say("  boundary v_max^2 = 1/2 + (T/t)^2/4 (by hand: weight (1+tau)/2 forward, (1-tau)/2 back on two links); max deviation at multiples of 1/8:", chk)
R['S1']['boundary']="v_max^2 = 1/2 + tau^2/4"
# ---- hinge pairings
def test(name, alpha_of, tag):
    sel = [p for p in pts if alpha_of(p) is not None]
    res = {}
    for label, fv, ft in [("v/c_link=omega-alpha", lambda p,u: p['v']/(math.sqrt(3)/2)-u, None),
                          ("T/t=omega-alpha", lambda p,u: p['tau']-u, None),
                          ("T/t=2sqrt(alpha omega)", lambda p,u: p['tau']-math.sqrt(max(0,1-u*u)), None),
                          ("T/t=+-2sqrt(alpha omega)", lambda p,u: abs(p['tau'])-math.sqrt(max(0,1-u*u)), None),
                          ("(sqrt3/2 T/t)^2+v^2=1", lambda p,u: (0.75*p['tau']**2+p['v']**2)-1, None),
                          ("v=omega-alpha (cube sides/tick, c=1)", lambda p,u: p['v']-abs(u), None),
                          ]:
        ok = sum(1 for p in sel if abs(fv(p, 2*alpha_of(p)[1]-1 if False else alpha_of(p)[1]-alpha_of(p)[0]))<1e-9)
        res[label] = (ok, len(sel))
    say(name); [say("   %-40s %d / %d patterns" % (k, *v)) for k,v in res.items()]
    R['hinge_'+tag] = res
# pairing A: empty (alpha) vs step (omega) ticks
test("Pairing A: alpha = share of empty ticks, omega = share of ticks with a step", lambda p: (p['e']/p['P'], 1-p['e']/p['P']), 'A')
# pairing B: forward steps vs backward steps (shares of steps)
test("Pairing B: alpha = backward share of steps, omega = forward share of steps (steps>0)", lambda p: (p['B']/(p['F']+p['B']), p['F']/(p['F']+p['B'])) if p['F']+p['B']>0 else None, 'B')
# pairing B restricted to one link only
one = [p for p in pts if sum(1 for v in p['a'] if v)<=1 and p['F']+p['B']>0]
say("Pairing B restricted to patterns using one link only (",len(one),"): T/t = omega_s-alpha_s share-of-steps times (1-empty)?")
bad = 0
for p in one:
    st=(p['F']+p['B'])/p['P']; u=(p['F']-p['B'])/(p['F']+p['B'])
    # net a = F-B on link, T=a; tau = (F-B)/P = st*u; v = |a| sqrt3/2 /P
    if abs(p['tau']-st*u)>1e-12: bad+=1
say("   tau = (step share) * u (exact), and v = (sqrt3/2)|tau|: null; so own time T/t equals u only when every tick steps. 2sqrt(alpha omega) never appears. mismatches with tau=st*u:", bad)
# any pattern with (T/t, v) = (2 sqrt(a w), w-a) in some units: scan for exact Pythagorean hits in pairing B with all ticks stepping
hits=[]
for p in pts:
    if p['e']==0 and p['F']+p['B']==p['P'] and p['P']<=8:
        u=(p['F']-p['B'])/p['P']
        for scale in (1.0, math.sqrt(3)/2, 2/math.sqrt(3), 0.5, 2.0):
            if abs(abs(p['tau'])*scale - math.sqrt(1-u*u))<1e-9 and abs(p['v']*scale-abs(u))<1e-9 and p['tau']!=0: hits.append((p['a'],p['P'],scale))
say("Exact joint hits (T/t, v) = (2 sqrt(a w), w-a) under any of 5 unit scalings, all-ticks-step patterns:", len(hits), hits[:4])
# natural counting for which (own time)^2+v^2: the interval itself
ok=0; tot=0
for p in tl:
    tot+=1
# interval per tick: s^2 = (3/4)tau^2 - v^2 = -Q/t^2. the hinge circle needs the other normalisation: divide by tau': (s/T')^2 + (v/T')^2 = 1 with T'=(sqrt3/2)T: identity only
d=max(abs(((p['minusQ']/p['P']**2)/(0.75*p['tau']**2)) + (p['v']**2/(0.75*p['tau']**2)) - 1) for p in tl)
say("Trivial circle: (sigma/T')^2 + (|x|/T')^2 = 1 with sigma=sqrt(-Q), T'=(sqrt3/2)T: max residual", d, "(an identity of the form; sigma/T' = sqrt(1-w^2), w=|x|/T' the speed per lattice time)")
# per lattice time: v_T = |x|/T' and sigma/T' = sqrt(1-v_T^2). hinge: u=v_T, tanh phi=v_T? alpha,omega=(1-+v_T)/2.
R['trivial_circle_residual']=d
# ---- S2: all four links each tick
say("S2 (each of four links steps in {+1,0,-1} every tick): net a in [-t,t]^4")
best=0; bestT0=0
rng = range(-4,5)
for a in itertools.product(rng, repeat=4):
    T=sum(a); s2=sum(v*v for v in a); x=math.sqrt(s2-T*T/4)/4
    best=max(best,x)
    if T==0: bestT0=max(bestT0,x)
say("  P=4: max |x|/t overall:", best, " (a=(4,4,..)? cube reach: sqrt3*... )  with T=0:", bestT0)
say("  by hand: |x|/t <= sqrt(3) (all four links forward on three, back on..: x=sum s_i a_i, |a_i|<=1): max = |sum eps_i a_i/2|; a=(1,1,1,-1)-type: ", max(np.linalg.norm((np.array(a)[:,None]*S).sum(0)) for a in itertools.product([-1,0,1],repeat=4)))
R['S2']={'max_v':best,'max_v_T0':bestT0}
# at rest: equal counts
say("rest under S1: period 4 +e1+e2+e3+e4: T/t = 1, x=0; under S2: T/t up to 4")
json.dump(R, open(os.path.join(D,"results.json"),"w"), indent=1, default=str)
