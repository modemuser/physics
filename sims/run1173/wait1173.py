import numpy as np, math
rng = np.random.default_rng(1173); M, b, a, K, n = 1.0, 10.0, 200, 4, 20000
x = np.arange(-a, a + 1); r = np.sqrt(x ** 2 + b ** 2); u = M / (2 * r); om = (1 + u) / 2; al = (1 - u) / 2
exact = float((4 * om ** 3 / al - 1).sum()); shap = 2 * M * 2 * math.asinh(a / b)
tot = np.zeros(n)
for i in range(len(x)):
    nodes = K * (2 * om[i]) ** 2; whole = int(nodes); nd = whole + (rng.random(n) < nodes - whole)
    # bits before the next tick, added over the nodes: a sum of nd waits, each geometric with tick chance alpha
    bits = rng.negative_binomial(nd, al[i])
    tot += bits / K
mean = float(tot.mean()) - len(x); se = float(tot.std() / math.sqrt(n))
print("mean time less %d cells: %.4f +- %.4f; sum of (4 omega^3/alpha - 1): %.4f (ratio %.4f); Shapiro to first order: %.4f (the sum over it %.4f)" % (len(x), mean, se, exact, mean / exact, shap, exact / shap))
far = rng.negative_binomial(K, 0.5, size=200000) / K
print("far away, one cell: mean %.4f steps, spread %.4f (1/sqrt 2 = %.4f); share of cells crossed in less than one step: %.3f; in no time at all: %.4f" % (float(far.mean()), float(far.std()), 1 / math.sqrt(2), float((far < 1).mean()), float((far == 0).mean())))
