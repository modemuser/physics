import sys, os
sys.dont_write_bytecode = True
from fractions import Fraction as F
import sympy as sp
D = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(D, 'results.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')

u = sp.symbols('u')
al = (1-u)/2; om = (1+u)/2
N = al/om; psi = 1+u
P('== 1. candidates, series in u (u = omega - alpha)')
cands = {'(a) alpha per tick': al, '(a\') 2alpha (a vs far 1/2)': 2*al, '(b) alpha/omega = N': N,
         '(d) k^2 = (1-u)/(1+u)': (1-u)/(1+u), '(e1) sqrt(N)': sp.sqrt(N), '(e2) sqrt(4 al om)=cos th': sp.sqrt(4*al*om),
         '(e3) 1-u^2 = N psi^2': 1-u**2, 'omega per tick vs far (psi)': 2*om}
for k, v in cands.items():
    P(k, ' ', sp.series(sp.simplify(v), u, 0, 3))
P('identities: alpha - N*omega =', sp.simplify(al-N*om), '; 2alpha - N*psi =', sp.simplify(2*al-N*psi),
  '; N psi^2 - 4 al om =', sp.simplify(N*psi**2-4*al*om), '; N psi - (1-u) =', sp.simplify(N*psi-(1-u)))
P('N/psi^2 =', sp.simplify(N/psi**2), ' series', sp.series(N/psi**2, u, 0, 3), '; alpha/(4 omega^3) - N/psi^2 =', sp.simplify(al/(4*om**3)-N/psi**2))
P('\n== 2. PPN reading: clock ~ 1 - c u, ruler psi^2 ~ 1 + 2u, gamma = 2/c; light speed rate/psi^2')
for k, v in [('2alpha', 2*al), ('N', N), ('sqrt N', sp.sqrt(N)), ('psi (bit rate)', psi), ('1', sp.Integer(1))]:
    c = -sp.diff(v, u).subs(u, 0)
    C = sp.series(v/psi**2, u, 0, 2).removeO()
    P(f'clock {k}: c = {c}, gamma = 2/c = {sp.Rational(2)/c if c != 0 else "inf"}; light speed clock/psi^2 ~ {C}')
P('light as a bit-driven chi on L=psi^2 places: time per link L/psi =', sp.simplify(psi**2/psi), '-> C = 1/psi ~', sp.series(1/psi, u, 0, 2).removeO())
P('light by CRY-662: L places x (omega/alpha) per place =', sp.simplify(4*om**2*om/al), '= 4 omega^3/alpha; C =', sp.simplify(al/(4*om**3)))

P('\n== 3S. static places, dots (exact counts, Sturmian pattern, window T ticks)')
def pattern(w, T):  # bit tick iff floor((t+1)w) > floor(t w)
    return [1 if (int((t+1)*w) > int(t*w)) else 0 for t in range(T)]
T = 30000
for w in [F(2,3), F(3,5), F(4,5), F(1,3), F(1,2)]:
    a = 1-w; pa = pattern(w, T); pf = pattern(F(1,2), T)
    d = 17  # distance, one step per tick: both ways delay d
    bit_rate = F(sum(pa), T); rest_rate = F(T-sum(pa), T)
    # received at far: delayed copies, same long-run rates; mean rest-run between bit dots:
    runs = []; r = 0
    for x in pa:
        if x: runs.append(r); r = 0
        else: r += 1
    mean_run = F(sum(runs), len(runs))
    P(f'omega={w} alpha={a}: bit-dot rate A/F = {bit_rate/F(1,2)} (psi=2om={2*w}), rest-dot rate A/F = {rest_rate/F(1,2)} (2al={2*a}), rest-dot/bit-dot at A = {float(rest_rate/bit_rate):.4f} (N={float(a/w):.4f}), mean rest run between bit dots = {float(mean_run):.4f}')

P('\n== 3D. drift reading: tick = step +1 (share omega) or -1 (share alpha); far F at rest; F pulses every tick, reflect at A; echo rate at F')
def echo_rate(w, T=6000):
    pa = pattern(w, T)
    xa = [0]
    for b in pa: xa.append(xa[-1] + (1 if b else -1))
    xa = [x + 2 for x in xa]  # A starts at +2 so F sends right
    recv = []
    for te in range(0, T//3):
        x = 0; t = te; reflected = False
        while t < T:
            if not reflected:
                x += 1; t += 1
                if x >= xa[t]: reflected = True
            else:
                x -= 1; t += 1
                if x <= 0: recv.append((te, t)); break
    # rate of echoes per F tick: pulses sent every tick te; echo arrival times spacing
    ts = sorted(r[1] for r in recv)
    ts = ts[len(ts)//4:]  # drop transient
    span = ts[-1] - ts[0]
    return F(len(ts)-1, span), len(ts)
for w in [F(2,3), F(3,5), F(4,5), F(1,3), F(1,2)]:
    a = 1-w; r, n = echo_rate(w)
    P(f'omega={w}: echo rate per tick = {float(r):.4f}, N = alpha/omega = {float(a/w):.4f}, 1/N = {float(w/a):.4f}')

P('\n== 4. classes of counts (E, Q out of 30): alpha, omega, alpha/omega, omega/alpha, 4 omega^3/alpha, 2 alpha, 2 omega')
cl = {'W (0,30)': (0,30), 'gluons': (10,20), 'singlets': (18,12), 'd^c': (16,14), 'L': (15,15), 'u^c': (18,12), 'X': (15,15), 'e^c': (24,6), 'quark doublets (14,16)': (14,16)}
for k, (E, Q) in cl.items():
    a = F(E, 30); w = F(Q, 30)
    P(f'{k}: alpha={a} omega={w} N=a/w={a/w if w else "-"} w/a={w/a if a else "inf"} 4w^3/a={4*w**3/a if a else "inf"} 2a={2*a} 2w={2*w}')
out.close()
