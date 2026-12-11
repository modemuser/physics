"""Run 1259, E4 check: deeper vertex-layer counts of {7,3}, {9,3}, {5,4}, {8,3} (same method as wrap_given.py)."""
import json, mpmath as mp
mp.mp.dps = 40
PI = mp.pi
def layers(p, q, cap):
    a = mp.acosh(mp.cos(PI / p) / mp.sin(PI / q)); m = mp.tanh(a / 2)
    def mul(X, Y):
        a1, b1, c1, d1 = X; a2, b2, c2, d2 = Y
        return (a1*a2 + b1*c2, a1*b2 + b1*d2, c1*a2 + d1*c2, c1*b2 + d1*d2)
    H = mul((1, m, m, 1), (-1, m, -m, 1))
    R = [(mp.expj(PI*k/q), 0, 0, 1/mp.expj(PI*k/q)) for k in range(q)]
    RH = [mul(r, H) for r in R]
    key = lambda z: (round(float(z.real), 12), round(float(z.imag), 12))
    seen = {key(mp.mpc(0))}; fr = [(1, 0, 0, 1)]; c = [1]
    while len(fr) < cap:
        new = []
        for g in fr:
            for h0 in RH:
                h = mul(g, h0); z = h[1] / h[3]
                k = key(z)
                if k not in seen: seen.add(k); new.append(h)
        c.append(len(new)); fr = new
    return c
out = {}
for p, q in [(7, 3), (9, 3), (8, 3), (5, 4)]:
    c = layers(p, q, 6000)
    out[f"{{{p},{q}}}"] = {"layers": c, "ratios": [round(c[i+1]/c[i], 5) for i in range(1, len(c)-1)]}
    print(p, q, c)
json.dump(out, open("tiling_deep.json", "w"), indent=1)
