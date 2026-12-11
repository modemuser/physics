"""Run 1225. Two bodies moving, with a field in time, by rules that need no lattice.
Body: `MassOnNet.turned`, turn m * clock, clock (1-u)/(1+u).  Field: one count u at the places,
u(t+1) + u(t-1) = 2 * (mean of u over the neighbours) + 2 * (s - its mean), s = S * (where both bodies are).
Start: two packets at rest, D apart; the field is the field at rest for them (so no switching-on wave).
Both bodies read the whole field, their own part too.
Measured: the gap between their middles.  Compared with: gap closing by a0 * t^2, where a0 is the pull on one
from the OTHER's field at rest alone: c^2 * m * cot(m) * (the clock's slope along the line, averaged over
the packet).  Control: one body alone with its own field."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
def slope_x(net, N):
    step = net.pos[net.dst] - net.pos[net.src]; step -= net.L * np.round(step / net.L)
    num = np.bincount(net.src, weights=(N[net.dst] - N[net.src]) * step[:, 0], minlength=net.P)
    den = np.bincount(net.src, weights=step[:, 0] ** 2, minlength=net.P)
    return num / den
def run(name, net, S, D, w, m, T, every, two=True):
    mid = np.array([net.L / 2] * 3); d = net.rel(mid)
    fA = net.packet(mid + np.array([-D / 2, 0, 0]), w); fB = net.packet(mid + np.array([D / 2, 0, 0]), w)
    rA, rB = net.density(fA), net.density(fB)
    s = S * (rA + (rB if two else 0)); u, c0 = net.rest_field(s); up = u.copy()
    if two:
        uB, _ = net.rest_field(S * rB); gB = slope_x(net, clock(uB))
        a0 = net.c ** 2 * m / np.tan(m) * (rA * gB).sum() * -1      # pull on A towards +x is minus the clock's slope
        print(f"{name}: {net.P} places; S = {S}, {D} apart, width {w}, m = {m};  field at a body's middle {u[net.nearest(mid + np.array([-D/2,0,0]))]:.4f}, half way {u[net.nearest(mid)]:.4f}")
        print(f"   pull on one from the other's field alone: {a0:.3e} a tick each tick")
        print("   tick     A at      B at      gap    gap closed   a0*t^2    closed/(a0 t^2)   off the line")
    xa0 = (rA[:, None] * d).sum(0); xb0 = (rB[:, None] * d).sum(0)
    for t in range(1, T + 1):
        N = clock(u); th = m * N
        fA = net.step_body(fA, th); rA = net.density(fA)
        if two: fB = net.step_body(fB, th); rB = net.density(fB)
        s = S * (rA + (rB if two else 0)); c0 = (net.q * s).sum() / net.q.sum()
        u, up = 2 * net.mean_nb(u) - up + 2 * (s - c0), u
        if t % every == 0:
            xa = (rA[:, None] * d).sum(0)
            if two:
                xb = (rB[:, None] * d).sum(0); closed = (xb0[0] - xa0[0]) - (xb[0] - xa[0])
                print(f"   {t:4d}  {xa[0]:8.3f}  {xb[0]:8.3f}  {xb[0] - xa[0]:7.3f}   {closed:8.4f}   {a0 * t * t:8.4f}      {closed / (a0 * t * t):6.3f}         {max(np.hypot(xa[1], xa[2]), np.hypot(xb[1], xb[2])):.4f}")
            else:
                print(f"   {t:4d}  alone: moved {np.linalg.norm(xa - xa0):.5f}")
lat = Net(*lattice(28), 1.0)
run('lattice', lat, 0.6, 16.0, 4.0, 1.0, 60, 10)
print("lattice, one body alone with its own field:"); run('lattice', lat, 0.6, 16.0, 4.0, 1.0, 60, 30, two=False)
liq = Net(*liquid(52), 0.48)
run('liquid', liq, 1.0, 13.0, 4.0, 1.0, 100, 20)
print("liquid, one body alone with its own field:"); run('liquid', liq, 1.0, 13.0, 4.0, 1.0, 100, 50, two=False)
