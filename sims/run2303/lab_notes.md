# Run 2303: the observer's counts from the structure
Tom (12 Dec): "Find it in the structure ... Let's build this thing."
Searched: run 2302 (candidates), run 1763 / CRY-781 (the boost plane v+, v-, null, <v+, v-> != 0), CRY-1512 (the
observer's time w = sum of the null links, <w, w> = -(n - 8)(n - 9)), CRY-246 (orientations).
Built (physics.observer; tested): boost_plane(n, order), counts_of(x), structural_observer(n, k, order).
    Q(x) = -<x, v->,  E(x) = -<x, v+>,  <v+, v-> = -1,  x_plane = Q v+ + E v-,  <x_plane, x_plane> = -2 Q E,
    Q(T^k x) = lambda^k Q(x),  E(T^k x) = lambda^-k E(x)        (T keeps the form; T v+- = lambda^(+-1) v+-),
so the observer's time w has two positive counts, and k turns of E_n move its depth by exactly k ln lambda_n:
    y_k = y0 + k ln lambda_n,   y0 = (1/2) ln(Q(w)/E(w)).
Predicted: counts positive and scaling exactly (held to 1e-14, E10 to E20); y0 order one (held).
## Results (`probe.txt`, `orient.txt`)
- y0 (standard order) = 0.340 (E10), 0.413 (E11), 0.4407 (E12; Q/E = 2.414182, near 1 + sqrt2 = 2.414214 but not
  equal), 0.447 (E13), 0.421 (E16), 0.359 (E20). The rest of w, off the plane, is space-like (|w_perp|^2 > 0).
- y0 depends on the orientation of the Coxeter element: the reversed order gives -y0 exactly (it swaps v+ and v-, so Q
  and E); the bipartite order -0.052. Over all 2048 orientations of E12 every y0 is distinct, in -0.455 .. +0.455 =
  +-1.96 turns (E10: 512 orientations, +-0.341 = +-2.10 turns).
## What this settles and what is next
- Settled, by the form: counting along the boost's two light-like directions is what the turns do to any time-like
  vector; the observer's depth after k turns is y0 + k ln lambda_n, with y0 fixed by the orientation to within two
  turns. The light mass after k turns: m = c / cosh^2(y0 + k ln lambda_n).
- Next: the window. Why the observer reads after a day (30 turns) or a frame (120): find it in the structure (the day
  as E9's translation, and what it becomes from E10 up).
