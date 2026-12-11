# Run 1191: Landau and Lifshitz's identity on a general metric

23 Nov 2026. Wrap up Einstein to the fullest. The all-orders step is the textbook's
identity: second slopes of (G^ab G^lm - G^al G^bm), G = root(-g) g^.., equal twice (-g) times
Einstein's tensor plus 16 pi (-g) times the field's stress t (seven terms, quadratic in the
first slopes of G). I had quoted t from memory. A proof in Lean is large and mechanical.

## Prediction
 L1  The identity holds at a point for any metric, any first and second slopes.

## Set-up
No functions: the metric at a point (flat plus a random symmetric part of size 0.05, 0.2, 0.5)
and random first and second slopes of that size; inverse, determinant and Einstein's tensor from
the definitions; eight draws a size (draws with the wrong sign of the determinant dropped).

## Results
 L1  HELD: largest left over 2e-16, 2e-15, 4e-12 against terms of size 0.5, 2, 23. At size 0.5
     the field's stress is as large as Einstein's tensor.
 First attempt failed (6e-2): a leftover line in my script had set most of t to nothing; found
 from the size of the left over (first order, where t is second order) and corrected.

## What it says
The identity is algebra at a point in the metric and its slopes, so a check at random points
is a strong check. The formula quoted from memory is right. Not a Lean proof.
