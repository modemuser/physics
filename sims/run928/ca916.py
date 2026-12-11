"""Run 916 engine: bit-sliced Margolus block CA on an L x L torus.

State S: uint64 array of shape (L, L, W). Bit r of S[i, j, w] is cell (i, j) of replica 64*w + r.
Block with corner (2b+o, 2c+o): a = top-left, b = top-right, c = bottom-left, d = bottom-right
(rows i, columns j), the same convention as `Blk` in Physics/Circ914.lean.
"""
import numpy as np

ONES = np.uint64(0xFFFFFFFFFFFFFFFF)


def critters(a, b, c, d):
    """Critters: s = 2 unchanged; else complement; s = 3 also rotate 180 deg (a<->d, b<->c)."""
    x1, y1, x2, y2 = a ^ b, a & b, c ^ d, c & d
    E2 = (x1 & x2) | (~x1 & ~x2 & (y1 ^ y2))
    E3 = (x1 & y2) | (x2 & y1)
    keep, rot, comp = E2, ~E2 & E3, ~E2 & ~E3
    return ((keep & a) | (rot & ~d) | (comp & ~a),
            (keep & b) | (rot & ~c) | (comp & ~b),
            (keep & c) | (rot & ~b) | (comp & ~c),
            (keep & d) | (rot & ~a) | (comp & ~d))


def critters_inv(a, b, c, d):
    """Inverse of Critters: the rotation happens on s = 1 instead of s = 3."""
    x1, y1, x2, y2 = a ^ b, a & b, c ^ d, c & d
    E2 = (x1 & x2) | (~x1 & ~x2 & (y1 ^ y2))
    E1 = (x1 & ~(c | d)) | (x2 & ~(a | b))
    keep, rot, comp = E2, ~E2 & E1, ~E2 & ~E1
    return ((keep & a) | (rot & ~d) | (comp & ~a),
            (keep & b) | (rot & ~c) | (comp & ~b),
            (keep & c) | (rot & ~b) | (comp & ~c),
            (keep & d) | (rot & ~a) | (comp & ~d))


def tron(a, b, c, d):
    """Tron: complement a block whose four cells are equal; otherwise unchanged."""
    E = ~(a ^ b) & ~(a ^ c) & ~(a ^ d)
    return a ^ E, b ^ E, c ^ E, d ^ E


def identity(a, b, c, d):
    return a, b, c, d


RULES = {"critters": critters, "tron": tron, "identity": identity}


def step(S, rule, o):
    """One Margolus step with offset o in {0, 1}; returns a new array."""
    if o:
        S = np.roll(S, (-1, -1), axis=(0, 1))
    T = np.empty_like(S)
    a, b, c, d = rule(S[0::2, 0::2], S[0::2, 1::2], S[1::2, 0::2], S[1::2, 1::2])
    T[0::2, 0::2], T[0::2, 1::2], T[1::2, 0::2], T[1::2, 1::2] = a, b, c, d
    if o:
        T = np.roll(T, (1, 1), axis=(0, 1))
    return T


def random_state(L, W, rng):
    return rng.integers(0, 2**64, size=(L, L, W), dtype=np.uint64)


def lean_critters(x):
    """The Lean definition on a tuple of four bools (for the table check)."""
    a, b, c, d = x
    s = a + b + c + d
    if s == 2:
        return (a, b, c, d)
    if s == 3:
        return (1 - d, 1 - c, 1 - b, 1 - a)
    return (1 - a, 1 - b, 1 - c, 1 - d)


def self_check():
    # 1. the bitwise rule equals the Lean table on all 16 blocks (bit r of the word = block r)
    a, b, c, d = (np.array([sum(((r >> q) & 1) << r for r in range(16))], dtype=np.uint64)
                  for q in (0, 1, 2, 3))
    out = critters(a, b, c, d)
    for r in range(16):
        x = tuple((r >> q) & 1 for q in range(4))
        got = tuple(int((int(o[0]) >> r) & 1) for o in out)
        assert got == lean_critters(x), (x, got)
    # 2. the inverse inverts it on all 16 blocks
    back = critters_inv(*out)
    for q, v in enumerate((a, b, c, d)):
        assert int(back[q][0]) & 0xFFFF == int(v[0]) & 0xFFFF
    # 3. a full step is a bijection: undo it with the inverse rule on a random torus
    rng = np.random.default_rng(1)
    S = random_state(8, 2, rng)
    for o in (0, 1):
        T = step(S, critters, o)
        assert np.array_equal(step(T, critters_inv, o), S)
        assert np.array_equal(step(step(S, tron, o), tron, o), S)   # Tron is an involution
    # 4. alternating-frame particle number is conserved (known, our reading):
    #    y_t = x_t xor (t mod 2) has the same number of live cells at every step
    S = random_state(16, 1, rng)
    def ycount(S, t):
        X = S if t % 2 == 0 else ~S
        return int(np.bitwise_count(X).sum())
    n0 = ycount(S, 0)
    for t in range(20):
        S = step(S, critters, t % 2)
        assert ycount(S, t + 1) == n0
    return True


if __name__ == "__main__":
    print("self check:", self_check())
