import json, mpmath as mp
mp.mp.dps = 60
def Einv(W, w):
    p = w*w; s = mp.mpf(0)
    for L in range(0, W+1):
        s += mp.binomial(W, L)*p**L*(1-p)**(W-L)/max(L, 1)
    return s
def wait(W, u):
    a = (1-u)/2; w = (1+u)/2
    return 1/(2*a*w*Einv(W, w))
def rel(W, u): return wait(W, mp.mpf(u))/wait(W, mp.mpf(0))
def coeffs(W):
    f = lambda u: rel(W, u)
    return [mp.diff(f, 0, n)/mp.factorial(n) for n in (1, 2)]
out = {'B': {}}
for W in (8, 24, 30, 64, 240, 720, 900, 4096, 20000):
    c1, c2 = coeffs(W)
    out['B'][W] = dict(c1=float(c1), c2=float(c2), W_times_c1_minus_2=float(W*(c1-2)),
                       rel_at_u_0p3=float(rel(W, 0.3)), limit_at_0p3=float(1.3/0.7))
    print(W, mp.nstr(c1, 10), mp.nstr(c2, 10), mp.nstr(W*(c1-2), 8))
# link time (L places per link times the wait): relative E[L] * wait
for W in (30, 900):
    f = lambda u: (1+u)**2*rel(W, u)
    print('link', W, mp.nstr(mp.diff(f, 0, 1), 10), '(limit 4)')
    out['B'][W]['link_c1'] = float(mp.diff(f, 0, 1))
# A: excess of places left behind, source of share w for t0 ticks, then empty space
w = mp.mpf('0.65'); t0 = 1000; A = {}
for t in (1000, 2000, 10000, 10**6, 10**9):
    hist = (t0*w*w + (t-t0)/mp.mpf(4))/(t/mp.mpf(4)) - 1
    A[t] = dict(history=float(hist), predicted=float((4*w*w-1)*t0/t))
    for W in (30, 900):
        inside = max(0, min(W, t0 - (t - W)))
        A[t]['window_%d' % W] = float((inside*w*w + (W-inside)/mp.mpf(4))/(W/mp.mpf(4)) - 1)
out['A'] = A
for t, v in A.items(): print(t, v)
json.dump(out, open('results.json', 'w'), indent=1, default=str)
