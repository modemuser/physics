"""Run 1121: light on the lattice with the offsets a boost asks for, against the boosted field (see lab_notes.md)."""
import math
def NL(U): u = U / 2; return (1 - u) / (1 + u), (1 + u) ** 2
def speed(c, F, sgn, p=1e-4):
    """speed of light along (sgn = +1) or against (-1) the offsets, from sin E = c sin|p - E F| at long waves"""
    E = c * p
    for _ in range(400): E = math.asin(c * math.sin(abs(sgn * p - E * F)))
    return E / p
V = 1e-4
for U in (0.002, 0.02, 0.2, 0.4):
    n, l = NL(U); c = n / l; want_p, want_m = c + (1 - c * c) * V, c - (1 - c * c) * V; Fex = -(1 / c ** 2 - 1) * V; Flin = -4 * U * V
    sp, sm = speed(c, Fex, 1), speed(c, Fex, -1); lp, lm = speed(c, Flin, 1), speed(c, Flin, -1); drag = (1 - c * c) * V
    print("U = %-6g c = %.6f: drag wanted %.4e. With F = -(1/c^2 - 1) V: along %.1e, against %.1e of the drag off. With F = -4 U V: along %+.4f, against %+.4f of the drag off (15/8 U = %.4f; exact (1/c^2 - 1)/(4U) - 1 = %.4f)"
          % (U, c, drag, (sp - want_p) / drag, (sm - want_m) / drag, (lp - want_p) / drag, (lm - want_m) / drag, 15 / 8 * U, (1 / c ** 2 - 1) / (4 * U) - 1))
