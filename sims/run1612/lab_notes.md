# run1612: E8-perp null links for storeys d=1..8 (E10..E17)

Searched first: `registry.py find "null vectors E8-perp"` (CRY-041 and others on E10's form; nothing on E_{9+d} perp with d>1),
`registry.py find "A_3 dual body-centred simplex"` (0), `seen.py "null links tetrahedron"` (0), `seen.py "storey E12 time vector"` (0).
Not previously recorded in this form.

Tested: M_d = E8-perp in Q(E_{9+d}) = T_{2,3,d+6}; Gram, det, signature, time vector w, shortest null vectors, basis,
simplex of space parts in A_d^*, S = (2/(d+1))J - I = -s_w, roots c9.. in null basis, d=3 shell table.

Predictions (written before running):
1. rank d+1, det -d, signature (d,1), w.w = -d(d+1). M is saturated automatically (Q = E8 + M, E8 unimodular).
2. d+1 forward, d+1 backward shortest nulls at |t|=1/(d+1), Gram I-J, sum = w, Z-basis (det N = +-1).
3. Space parts = weights of the standard rep of A_d (orbit of omega_1 or omega_d), norm d/(d+1). d=3: (1/2)(+-1,+-1,+-1), tetrahedron; 8 links = bcc nearest neighbours.
4. S = -s_w, S^2=I, preserves I-J: exact. Prediction (new): S is integral only for d=1 (needs (d+1) | 2); for d>=2 S is not a map of M to itself.
5. c9.. = n_i - n_{i+1} (differences). c8's M-part: prediction its norm 2 - 2 = 0 (E8-part is the weight of norm 2), so it is itself a null vector: c8 = n_j + E8 part.
6. d=3 shells: null vectors only at t = k/4; counts by t: 8 at |t|=1/4; more at 1/2... not predicted exactly.

## Results (run.py, exact; one round, 1 s)
All d=1..8: rank d+1, det -d, signature (d,1), w.w = -d(d+1), Q = E8 + M with unimodular basis change (det +-1), so M saturated.
Shortest nulls at |t| = 1/(d+1): exactly 2(d+1) = d+1 forward + d+1 backward; Gram I-J; sum forward = w; unimodular change of basis (det N = +-1) so Z-basis.
Space parts: Dynkin labels of forward = orbit of omega_1 (weights of the standard rep) after orienting w; backward = negatives; norm d/(d+1).
d=3 space coords in orthonormal basis (roots a=(1,-1,0), b=(0,1,-1), c=(-1,-1,0) of A3=D3): forward (1/2)(1,-1,-1),(-1,1,-1),(-1,-1,1),(1,1,1) = even number... (three of them have two minus signs, (1,1,1) none: even count 0 or 2); backward = negatives (odd). Together all 8 (+-1/2)^3 = nearest neighbours of bcc = A3^*.
S = (2/(d+1))J - I = -s_w exactly, S^2=I, S^T(I-J)S=I-J for all d. S is integral only for d=1.
Roots: c_{8+j} = n_j - n_{j+1} (j=1..d). c8: its M-part is null (norm 2 - 2), equal to -n_1 for d>=2 (a backward link, time -1/(d+1)), i.e. c8 = -n_1 + (E8 part of norm 2); for d=1 it is +n_2 (conventions coincide).
d=3 shell table (time t = v.w/w.w, counts of norm 0 / -2 / +2; complete for |t|<=1, enumeration bound P<=26; all norms even, no odd-norm vectors found):
t=0: zero vector, 12 norm 2 (the A3 roots); |t|=1/4: 4 null, 12 norm 2; |t|=1/2: 8 null, 6 norm -2, 24 norm 2; |t|=3/4: 16 null, 12 norm -2, 24 norm 2; |t|=1: 8 null, 24 norm -2, 48 norm 2. (counts per sign of t.)
Predictions: all items confirmed. Failed/unforeseen: none, except the d=1 orientation is ambiguous (both classes coincide), and that I had not predicted S integral only at d=1 as a fact (it was predicted, confirmed). Limits: shell table only d=3, |t|<=1; null enumeration for d>=7 bound P<=6 (shortest nulls have P<2, found). Not shown: anything about E_n beyond this M.
Slip: none. Files: run.py, results.json.
