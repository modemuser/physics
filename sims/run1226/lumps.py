"""Run 1226, a look at the field a heavy body lays down: how even is it at one distance?
For shells one spacing thick: the mean of u, its spread within the shell, and the spread set against how much
the mean changes over one spacing (the slope).  Above one: place to place the field changes more by its
unevenness than by the heavy body's pull."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
def look(name, net, S):
    mid = np.array([net.L / 2] * 3); h = net.nearest(mid); s = np.zeros(net.P); s[h] = S
    u, _ = net.rest_field(s); r = np.sqrt((net.rel(net.pos[h]) ** 2).sum(1))
    print(f"{name}:  distance   mean u    spread in the shell   slope a spacing   spread/slope   (links a place {net.q.mean():.2f}, from {int(net.q.min())} to {int(net.q.max())})")
    for rr in (6, 9, 12, 15):
        a = u[np.abs(r - rr) < 0.5]; b = u[np.abs(r - rr - 1) < 0.5]
        print(f"            {rr:4d}    {a.mean():.5f}      {a.std():.5f}            {a.mean() - b.mean():.5f}          {a.std() / (a.mean() - b.mean()):5.2f}")
    # does the field follow the number of links a place has?
    sel = np.abs(r - 12) < 1.5
    print(f"            at distance 12: u at places with few links {u[sel & (net.q <= 7)].mean():.5f}, with many (10 or more) {u[sel & (net.q >= 10)].mean():.5f}" if (sel & (net.q >= 10)).any() else "")
look('lattice', Net(*lattice(28), 1.0), 0.6)
look('liquid ', Net(*liquid(48), 0.48), 1.0)
