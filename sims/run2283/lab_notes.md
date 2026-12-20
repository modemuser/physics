# Run 2283: the three mass levels of run 2282 carried into E12's stretch
Searched: as runs 2273 and 2282 (lambda_12 from E12's Coxeter element; three levels = ring of five modes k = 0, +-1, +-2).
Tested: put the five family vectors c'_a (labels.CSB5) into E12 (E8 = its first eight nodes), form each level's plane
(Fourier modes over a), and expand it in the eigenvectors of E12's Coxeter element c12: the stretch lambda_12, the
shrink 1/lambda_12, the turning ones.
Prediction: screen (k = +-1) on the stretch, hidden (k = +-2) on the shrink, steady (k = 0) on neither. Guide only:
measured gaps ~ lambda_12^23 (mu/e) and lambda_12^12 (tau/mu).

## Results (`out.txt`, < 1 s)
- E8 sits in E12 as its first eight nodes (Cartan blocks equal). The tick moves the five family vectors round the ring
  a -> a + 1. E12's Coxeter element preserves the form; moduli 1.261231 (stretch), 0.792876 (shrink), ten of modulus 1.
- k = 0: the five family vectors add to zero, so the steady level has no direction in E8 at all; the stretch cannot
  touch it.
- k = +-1 (screen) and k = +-2 (hidden): both planes lie partly on the stretch, partly on the shrink, partly on the
  turning directions, with comparable weights (stretch 13.5 / 35.8 and 2.0 / 22.7 for the two basis vectors).
  Prediction FAILED: the stretch does not follow the modem's split.
- What the stretch does to the four-dimensional family space: one direction grows as lambda_12^N, one shrinks as
  lambda_12^-N, two turn. This is what any four-dimensional space does under one boost plane: generic, not a property
  of the families.
## Verdict
The geometry of the planes gives no hierarchy. If E12's stretch makes the masses, it does so through how many steps a
level's diagram takes, not through where its plane sits.
