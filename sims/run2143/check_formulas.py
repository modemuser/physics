"""run2143: the causal set's size against closed forms (exact; source of class 0, start phase 0)."""
from plate import *
from math import comb
import json
forms = {'Q2': lambda t: (t // 2) * ((t + 1) // 2) if t > 1 else 1,
         'SQ3a': lambda t: t * (2 * t - 1),
         'SQ3b': lambda t: t * (t + 1) if t > 1 else 1,
         'TRI123': lambda t: (3 * t * t - 2 * t + (2 if t % 2 == 0 else 1)) // 2,
         'BCC3': lambda t: comb(t + 2, 3),
         'BCC3m': lambda t: t ** 3,
         'BCC4p': lambda t: (2 * t ** 3 - 3 * t * t + 7 * t - 3) // 3}
text = {'Q2': 'floor(t/2) ceil(t/2)', 'SQ3a': 't (2t - 1)', 'SQ3b': 't (t + 1)', 'TRI123': '(3 t^2 - 2 t + 2)/2 (t even), (3 t^2 - 2 t + 1)/2 (t odd)',
        'BCC3': '(t + 2)(t + 1) t / 6', 'BCC3m': 't^3', 'BCC4p': '(2 t^3 - 3 t^2 + 7 t - 3)/3'}
out = {}
for name, f in forms.items():
    A = make(name, 128 if make(name, 8).kind != 'BCC' else 40)
    T = (60 if name != 'Q2' else 120) if A.kind != 'BCC' else 18
    Rb = np.zeros(A.N, dtype=bool); Rb[0] = True
    ok = True; got = []
    for t in range(T):
        A.reach(Rb, t); got.append(int(Rb.sum())); ok &= got[-1] == f(t + 1)
    out[name] = dict(formula=text[name], holds_for_ticks_1_to=T, holds=bool(ok), first=got[:8])
    print(name, text[name], ok, got[:8])
A = make('BCC4c', 40); Rb = np.zeros(A.N, dtype=bool); Rb[0] = True; got = []
for t in range(18):
    A.reach(Rb, t); got.append(int(Rb.sum()))
out['BCC4c'] = dict(counts=got, ratio_to_t_cubed_at_18=got[-1] / 18 ** 3, third_differences=[int(x) for x in np.diff(got, 3)])
print('BCC4c', got, got[-1] / 18 ** 3, np.diff(got, 3))
save('causal_formulas', out)
