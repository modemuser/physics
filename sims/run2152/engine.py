"""run2152: one tick of the plate with BOTH inputs (exact integers; dots-only forms).

free hop (theta, run 2139):   (x, a) -> (x + g n_j, W a),  g = <W a, theta>,  j = 1 + (t mod 4)   (code: j = (phase + t) % 4)
meeting root of two on one pixel: r = a + b if <a,b> = -1, r = a - b if <a,b> = +1, none for 0, +-2.
reflection in r (dots only), sign e:  hop e <a, r> on link j, a -> s_r a:
    product -1: (a, b) -> (-b, -a), both hop +e.
    product +1, 'own' (each uses own minus other): (a, b) -> (b, a), both hop +e.
    product +1, 'one' (one mirror r = a - b, a = the one listed first): (a, b) -> (b, a), a hops +e, b hops -e.
Variants:
    'free'  no meetings.
    'A'     every chronon hops freely (theta); then, where two share a pixel with product +-1, both are reflected in r.
    'Ap'    the meeting first (on the roots and pixels at the start of the tick), then the free hop of all.
    'B'     decided at the start of the tick: a chronon that meets gets c and the reflection in r = c a +- c b
            (run 2151's tick: (a, b) -> (-c b, -c a) or (c b, c a), hop +e) INSTEAD of the free hop; all others hop freely.
Who meets, with more than two on a pixel:
    'V0'    nobody meets unless exactly two chronons are on the pixel (and their product is +-1).
    'V4'    a pair meets if each is the other's only partner (product +-1) on the pixel, whoever else is there.
geom: 'link' = a pixel is a point of the link lattice Z^4 (as run 2151); 'plate' = a pixel of layout (ii) of run 2139
(Z^2, as run 2146); L: a torus of side L in the chosen geometry (positions are kept unwrapped in Z^4).
Everything is computed from the values at the start of each half step, all pixels at once."""
from common import *

G1 = (R[WPERM] @ C8 @ TH).astype(np.int64)            # g(a) = <W a, theta>
LAY2 = LAYOUTS[1]                                     # layout (ii): n1..n4 -> +e1, -e1, +e2, -e2
assert LAY2.shape == (4, 2)
assert (G1 == -(R[CPERM] @ C8 @ TH)).all()            # <W a, theta> = -<c a, theta>   (W = s_theta c)
_EYE = {}


def key(x, geom, L):
    y = x if geom == 'link' else x @ LAY2
    return y % L if L else y


def who_meets(ia, x, multi, geom, L):
    n = ia.shape[1]
    if n not in _EYE:
        _EYE[n] = np.eye(n, dtype=bool)
    y = key(x, geom, L)
    same = (y[:, :, None, :] == y[:, None, :, :]).all(-1) & ~_EYE[n]
    pr = PR[ia[:, :, None], ia[:, None, :]]
    partner = same & (np.abs(pr) == 1)
    pc = partner.sum(-1)
    k = partner.argmax(-1)
    if multi == 'V0':
        m = (same.sum(-1) == 1) & (pc == 1)
    else:
        m = (pc == 1) & (np.take_along_axis(pc, k, 1) == 1)
    prk = np.take_along_axis(pr, k[:, :, None], 2)[:, :, 0]
    return m, k, prk


def _hop_sign(m, k, prk, plus1, e):
    n = m.shape[1]
    h = np.full(m.shape, e, dtype=np.int64)
    if plus1 == 'one':
        later = np.arange(n)[None, :] > k                 # this chronon is listed after its partner
        h = np.where((prk == 1) & later, -e, e)
    return np.where(m, h, 0)


def step(ia, x, t, var, plus1='own', multi='V0', e=1, geom='link', L=None, phase=0):
    """one tick; ia (S, n) root indices, x (S, n, 4) link coordinates. Returns (ia, x, met) with met (S, n) bool."""
    j = (phase + t) % 4
    x = x.copy()
    if var == 'free':
        x[:, :, j] += G1[ia]
        return WPERM[ia], x, np.zeros(ia.shape, bool)
    if var == 'A':
        x[:, :, j] += G1[ia]
        ia = WPERM[ia]
        m, k, prk = who_meets(ia, x, multi, geom, L)
        ob = np.take_along_axis(ia, k, 1)
        ia = np.where(m, np.where(prk == -1, NEG[ob], ob), ia)
        x[:, :, j] += _hop_sign(m, k, prk, plus1, e)
        return ia, x, m
    if var == 'Ap':
        m, k, prk = who_meets(ia, x, multi, geom, L)
        ob = np.take_along_axis(ia, k, 1)
        ia = np.where(m, np.where(prk == -1, NEG[ob], ob), ia)
        x[:, :, j] += _hop_sign(m, k, prk, plus1, e)
        x[:, :, j] += G1[ia]
        return WPERM[ia], x, m
    if var == 'B':
        m, k, prk = who_meets(ia, x, multi, geom, L)
        ob = CPERM[np.take_along_axis(ia, k, 1)]
        x[:, :, j] += np.where(m, _hop_sign(m, k, prk, plus1, e), G1[ia])
        ia = np.where(m, np.where(prk == -1, NEG[ob], ob), WPERM[ia])
        return ia, x, m
    raise ValueError(var)


def sep(x, geom):
    """L1 separation of chronons 0 and 1 in the chosen geometry."""
    d = x[:, 0] - x[:, 1]
    if geom == 'plate':
        d = d @ LAY2
    return np.abs(d).sum(-1)
