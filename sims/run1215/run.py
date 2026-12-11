"""Run 1215. Two bodies, each moved by hand to one of two places at tick 0, read with delay.
A: old place 0, new places -s (i=0), +s (i=1).  B: old place D, new places D-s (j=0), D+s (j=1).
A possibility's pair part a tick: half of what A reads of B (as it has arrived) plus half of what
B reads of A.  Reading = 1/distance to where the other was when the amount left (m_a m_b = 1).
Delta(T) = sum over ticks of (r00 + r11 - r01 - r10)."""
D, s = 40, 5
A = {0: -s, 1: s}; B = {0: D - s, 1: D + s}
A_old, B_old = 0, D

def reads(x, y_new, y_old, t):
    # the other body's new place is seen once an amount from it has had time to arrive
    return 1.0 / abs(x - y_new) if t >= abs(x - y_new) else 1.0 / abs(x - y_old)

def pair(i, j, t):
    return 0.5 * (reads(A[i], B[j], B_old, t) + reads(B[j], A[i], A_old, t))

rest = sum(sg / abs(A[i] - B[j]) for i, j, sg in [(0,0,1),(1,1,1),(0,1,-1),(1,0,-1)])
print(f"at rest, a tick: {rest:.6f}")
first = min(abs(A[i] - B[j]) for i in A for j in B); last = max(abs(A[i] - B[j]) for i in A for j in B)
print(f"nearest pair {first} ticks apart, farthest {last}")
delta = 0.0
for T in range(1, 121):
    t = T - 1
    delta += pair(0,0,t) + pair(1,1,t) - pair(0,1,t) - pair(1,0,t)
    if T in (1, 10, 29, 30, 31, 35, 40, 41, 45, 50, 51, 60, 80, 100, 120):
        print(f"T={T:4d}  Delta={delta:+.6f}   at-rest line T*rate={T*rest:+.6f}   difference={delta - T*rest:+.6f}")
