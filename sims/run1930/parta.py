"""Run 1930 Part A: exact Fourier data of the thirty bits of every root."""
import os, sys, json
from fractions import Fraction as Fr
from collections import Counter, defaultdict
sys.path.insert(0, '<local-path>')
import numpy as np
import sympy as sp
from physics import e8, tick, labels
HERE = os.path.dirname(os.path.abspath(__file__))
s5 = sp.sqrt(5)

def decompose(g):
    f = sum(g)
    c1 = Fr(f, 30)
    a2 = Fr(sum(g[s] * (-1) ** s for s in range(30)), 30)
    r1 = [Fr(g[s]) - c1 - a2 * (-1) ** s for s in range(30)]
    p3 = [sum(r1[s] for s in range(t, 30, 3)) / 10 for t in range(3)]
    r2 = [r1[s] - p3[s % 3] for s in range(30)]
    p5 = [sum(r2[s] for s in range(t, 30, 5)) / 6 for t in range(5)]
    res = [r2[s] - p5[s % 5] for s in range(30)]
    return f, c1, a2, p3, p5, all(x == 0 for x in res)

def three(p3):
    x0, x1, x2 = p3
    assert x0 + x1 + x2 == 0
    a3sq = x0 * x0 + (x1 - x2) ** 2 / 3          # |z|^2, z = x0 - i (x1-x2)/sqrt3
    return a3sq, x0, (x1 - x2)             # Re z = x0, Im z = -(x1-x2)/sqrt3

def five(p5):
    y = p5
    assert sum(y) == 0
    R = [sum(y[t] * y[(t + m) % 5] for t in range(5)) for m in range(5)]
    c1_, c2_ = (s5 - 1) / 4, -(s5 + 1) / 4          # cos 2pi/5, cos 4pi/5
    out = []
    for k in (1, 2):
        ck1 = c1_ if k == 1 else c2_
        ck2 = c2_ if k == 1 else c1_
        a2 = sp.nsimplify(sp.Rational(4, 25) * (sp.Rational(R[0]) + 2 * sp.Rational(R[1]) * ck1 + 2 * sp.Rational(R[2]) * ck2))
        a2 = sp.expand(a2)
        # real part of z_k exactly
        rez = sp.expand(sp.Rational(2, 5) * (sp.Rational(y[0]) + sp.Rational(y[1] + y[4]) * ck1 + sp.Rational(y[2] + y[3]) * ck2))
        out.append((a2, rez))
    # numeric z_k for the phase
    zs = []
    for k in (1, 2):
        z = sum(complex(float(y[t])) * np.exp(-2j * np.pi * k * t / 5) for t in range(5)) * 2 / 5
        zs.append(z)
    return out, zs


def projectors():
    W = tick.tick_matrix()
    P = [np.eye(8, dtype=object)]
    Wo = W.astype(object)
    for _ in range(29):
        P.append(Wo.dot(P[-1]))
    Q1 = sum(P)
    Q2 = sum(((-1) ** t) * P[t] for t in range(30))
    Q3 = 3 * sum(P[3 * j] for j in range(10)) - Q1
    Q5 = 5 * sum(P[5 * j] for j in range(6)) - Q1
    assert (Q1 + Q2 + Q3 + Q5 == 30 * np.eye(8, dtype=object)).all()
    return Q1, Q2, Q3, Q5

def pnorm(a, Q):
    v = np.array(a, dtype=object)
    return Fr(int(e8.inner(a, [int(x) for x in Q.dot(v)])), 30)

def main():
    Q1, Q2, Q3, Q5 = projectors()
    rows = []
    allexact = True
    for r in e8.ROOTS:
        g = tick.bits(r)
        f, c1, a2, p3, p5, ok = decompose(g)
        assert f == tick.day_sum(r)
        allexact &= ok
        a3sq, re3, d3 = three(p3)
        (a51, re51), (a52, re52), = five(p5)[0]
        zs = five(p5)[1]
        E, Q = tick.counts(r)
        ms = Fr(sum(x * x for x in g), 30)
        # Parseval exactly: a5 sum rational
        s5sum = sp.nsimplify(a51 + a52)
        parseval = sp.Rational(ms.numerator, ms.denominator) - (sp.Rational(f * f, 900) + sp.Rational(a2.numerator, a2.denominator) ** 2 + sp.Rational(a3sq.numerator, a3sq.denominator) / 2 + s5sum / 2)
        # CRY-1235-type quantities
        n2, n3, n5 = pnorm(r, Q2), pnorm(r, Q3), pnorm(r, Q5)
        form1235 = Fr(f * f, 900) + n2 / 2 + n3 / 3 + n5 / 5
        c3 = float(np.arctan2(-(float(d3)) / np.sqrt(3), float(re3)))
        rows.append(dict(root=r, f=f, E=E, Q=Q, kind=labels.tick_frame_label(r).kind, old=labels.old_label(r).kind,
                         a2=a2, a2sq=a2 * a2, a3sq=a3sq, a51sq=a51, a52sq=a52, re51=re51, re52=re52, ms=ms, parseval=parseval,
                         c3=c3, c51=float(np.angle(zs[0])), c52=float(np.angle(zs[1])),
                         form1235=form1235, n2=n2, n3=n3, n5=n5,
                         ring_len=None))
    return rows, allexact
