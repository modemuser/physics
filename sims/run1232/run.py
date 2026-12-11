"""Run 1232. Two unequal bodies at rest: do their pulls on each other cancel, for four rules of what a body writes?
See lab_notes.md."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
RULES = {'the static cell,          mu*(1-u)':        lambda u: 1 - u,
         'far mass by mass x clock, mu/(1+u)':        lambda u: 1 / (1 + u),
         'one mark a bounce,        mu*(1-u)/(1+u)':  lambda u: (1 - u) / (1 + u),
         'the forced amount,        mu/(1+u)^2':      lambda u: 1 / (1 + u) ** 2}
def slope(net, N, ax=0):
    step = net.pos[net.dst] - net.pos[net.src]; step -= net.L * np.round(step / net.L)
    return np.bincount(net.src, weights=(N[net.dst] - N[net.src]) * step[:, ax], minlength=net.P) / np.bincount(net.src, weights=step[:, ax] ** 2, minlength=net.P)
def go(net, muA, muB, D=16.0, w=4.0):
    mid = np.array([net.L / 2] * 3)
    rA = net.density(net.packet(mid + np.array([-D / 2, 0, 0]), w)); rB = net.density(net.packet(mid + np.array([D / 2, 0, 0]), w))
    out = []
    for name, g in RULES.items():
        u = np.zeros(net.P)
        for it in range(60):                                   # the field and what is written must fit each other
            s = (muA * rA + muB * rB) * g(u); un, _ = net.rest_field(s); d = np.abs(un - u).max(); u = 0.5 * u + 0.5 * un
            if d < 1e-11: break
        N = clock(u); gN = slope(net, N)
        FA = -muA * (rA * gN).sum(); FB = -muB * (rB * gN).sum()        # a body at rest: its energy is its mass times the clock
        gu = slope(net, u); dN = -2 / (1 + u) ** 2                       # second measure: the clock's slope in the field at the place, times the field's step
        GA = -muA * (rA * dN * gu).sum(); GB = -muB * (rB * dN * gu).sum()
        uA, uB = (rA * u).sum(), (rB * u).sum()
        out.append((name, uA, uB, FA, FB, (FA + FB) / (0.5 * (abs(FA) + abs(FB))), (1 - uB ** 2) / (1 - uA ** 2) - 1, d, (GA + GB) / (0.5 * (abs(GA) + abs(GB)))))
    return out
net = Net(*lattice(28), 1.0)
print(f"eight links, box 56, {net.P} places; two packets of width 4, 16 apart, at rest")
for label, muA, muB in (("equal bodies (the control)", 0.25, 0.25), ("unequal, weak field", 0.10, 0.01), ("unequal, medium field", 0.50, 0.05), ("unequal, strong field", 1.20, 0.10)):
    print(f"\n{label}: what each would write alone {muA}, {muB}")
    print("   rule                                        field at A  at B    pull on A      pull on B    (sum)/(mean size), by steps of the clock; by the clock's slope times steps of the field")
    for name, uA, uB, FA, FB, r, pred, d, r2 in go(net, muA, muB):
        print(f"   {name:42s}  {uA:7.4f}  {uB:7.4f}  {FA:+.5e}  {FB:+.5e}   {r:+.5f}   second measure {r2:+.2e}" + (f"   by hand {pred:+.5f}" if 'bounce' in name else '') + ("   (not settled)" if d > 1e-8 else ''))
