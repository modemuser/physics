# Run 1414: the mirror about the stack (n nodes against 18 - n)

28 Nov. Part of the atlas of the stack and the web. Clean crystal only (tower/e8.py's order, node numbers).

## Searched first
`registry.py find` and `seen.py` run by the briefing's author are not repeated here; this sheet is an
atlas drawing and puts nothing on the map. Name `sims/run1414` checked free with `ls`.

## Tested
For n = 0..18, the plain diagram of the first n nodes (edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, 8-9, ...):
determinant, signs (plus/nought/minus), roots where finite, discriminant group (Smith form) and its
quadratic form. The textbook other definition (vectors at right angles to K = (-3; 1,...,1) in
the lattice of signature one-and-n) at n = 0, 1, 2. The split E_(10+m) = web + piece for m = 1..8,
and the piece's root system; the complement of storey n inside E8.

## Predicted (before the first run, by hand)
- P1 plain det = 9 - n for n = 3..18 and NOT for n = 0,1,2 (1, 2, 4).
- P2 n=3 (A2 + A1) gives 6 = 9 - 3: so the break is only at 0, 1, 2.
- P3 roots 2, 4, 8, 20, 40, 72, 126, 240 cumulatively for n = 1..8 (slabs 2, 2, 4, 12, 20, 32, 54, 114).
- P4 textbook gives 9 - n at n = 1, 2 (8, 7); at n = 0 it gives 1, not 9 (K = 3e is not primitive).
- P5 piece beside the web is a chain A_m (classes cyclic of m+1); and equals the complement of storey n
  in E8 (n = 8 - m); discriminant forms are negatives of each other.
- P6 classes are cyclic everywhere, including nine at 18 (so one ring of nine, not three times three).

## Results, slips
See the output of run.py (out.txt) and the sheet notes/atlas-stack-web/the-mirror-about-the-stack.md.

## Results (out.txt, out.json; run.py, half a second)
- P1 held; P2 held: plain det is 9 - n for n = 3..18 (6 at n=3: A2 + A1); it is 1, 2, 4 at n = 0, 1, 2.
  n = 9: determinant nought, one nought direction.
- P3 held: roots 2, 4, 8, 20, 40, 72, 126, 240.
- P4 held: textbook gives 8 (one vector of square 8) at n=1, 7 (table [[8,3],[3,2]]) at n=2, and
  the empty lattice (det 1) at n=0.
- P5 held for m = 1..8: the piece beside the web is exactly a chain A_m (m(m+1) vectors of square two,
  simple system is a path). Complement of storey n inside E8 is A_(8-n) for n = 3..7 only; for the plain
  n = 1, 2 it is E7 (126 roots) and D6 (60 roots). Discriminant forms of piece and storey are negatives
  for storeys 3..7 (plain) and 1, 2 (textbook).
- P6 held: all classes cyclic, except plain n=2 which is 2 x 2 (and n=0, 8: trivial). Nine at 18: one cyclic group of 9.
- Slip: none in the numbers. My first sketch of the root-type routine had dead code (left in run.py,
  harmless).
