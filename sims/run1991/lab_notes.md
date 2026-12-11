# Run 1991: the cyclotomic factors of the turn of E_n, n = 8 to 70 (7 Dec 2026)

**Why.** Run 1989 found that all three rings of the tick meet at thirty links.

**Searched first.** On file (November, the older atlas): the turning pockets: CRY-291, CRY-299, CRY-318, CRY-321, CRY-323 (computed), CRY-328 (Lean): a ladder of pockets E9 (Φ5), E13 (Φ8), E18 (Φ12), E25 (Φ18), E38 (Φ30), with E38 the permanent top; CRY-534 (E13's Φ8 pocket is a positive 4-space). CRY-1752 (run 1989): a ring of the tick is kept whole iff its period divides n − 9. Not on file: the two put together as one rule.

**Predictions.** None were written before running: a slip. This was a check done in the middle of a talk, then made a run.

**Tested.** The characteristic polynomial of the product of E_n's simple reflections, by the textbook formula, checked against the project's own Cartan matrices for n = 8 to 16; its cyclotomic factors for n = 8 to 70 (exact, sympy).

**Results.**
- E8: Φ30. E9: Φ1 Φ2 Φ3 Φ5, the tick's own polynomial. E10: none. E11: Φ2. E12: Φ3. E13: Φ2 Φ8. E14: Φ5. E15: Φ2 Φ3. E16: none. … E38: Φ30. E39: Φ2 Φ3 Φ5. E40: none.
- Φ2, Φ3, Φ5 occur exactly when 2, 3, 5 divide n − 9 (n = 8 to 70): run 1989's rule, now on the whole polynomial.
- Φ8 at n = 13, 21, 29, …; Φ12 at 18, 30, 42, …; Φ18 at 25, 43, 61; Φ30 at 8, 38, 68.
- One rule covers all of it: **the factor Φ_h with h the Coxeter number of the storey E_k occurs at E_n exactly when n ≡ k (mod h)**: h = 2 (E1), 3 (the triangle, k = 3), 5 (E4 = A4), 8 (E5 = D5), 12 (E6), 18 (E7), 30 (E8). Each storey's own turn comes back after its own Coxeter number of nodes. The November ladder 9, 13, 18, 25, 38 is k + h for k = 4 to 8: the first return of each.
- E8's turn returns at E38 and E68: thirty links apart. E9's pattern (Φ2 Φ3 Φ5) returns at E39.

**Limits.** The rule is read off the table for n ≤ 70, not proved; the identification of h = 2, 3, 5 with storeys E1, E3, E4 is by the Coxeter numbers of A1, A2, A4 and should be checked against the storeys' own turns. 'Occurs' means divides the Coxeter polynomial; the pocket's lattice and form were November's work and are not redone.
