"""Per-chunk class counts for the clocked 13-node network (mirrors Lean `cls` on `fastStep13 true`)."""
def bit(n,i): return n>>i&1
def nor(x,y): return 1-(x|y)
def f(n):
    b=lambda i: bit(n,i)
    return (nor(b(2),b(9)) + 2*(1-b(0)) + 4*(1-b(1)) + 8*nor(b(7),b(2)) + 16*(1-b(3)) + 32*(1-b(4))
            + 64*(1-b(5)) + 128*(1-b(6)) + 256*(1-b(12)) + 512*(1-b(8)) + 1024*(1-b(9))
            + 2048*(1-b(7)) + 4096*nor(b(10),b(11)))
def it(n,k):
    for _ in range(k): n=f(n)
    return n
def seqp(gs):
    for q in range(len(gs)):
        if gs[q+1:]+gs[:q+1]==gs: return q+1
    return 0
def cls(s):
    c=it(s,32); orb=[]; x=f(c)
    for _ in range(12): orb.append(x); x=f(x)
    P=orb.index(c)+1 if c in orb else 13
    cyc=[it(c,i) for i in range(P)]
    return (P, seqp([n%8 for n in cyc]), seqp([n//256%4 for n in cyc]), all(n//256%4==1 for n in cyc))
keys=[(6,6,1,True),(2,2,1,True),(2,2,2,False),(4,2,4,False)]
tot=[0]*4
for ch in range(8):
    cs=[cls(s) for s in range(1024*ch,1024*ch+1024)]
    cnt=[cs.count(k) for k in keys]; tot=[a+b for a,b in zip(tot,cnt)]
    print(ch, cnt, sum(cnt), max(c[0] for c in cs))
print("total", tot)
