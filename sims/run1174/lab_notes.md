# Run 1174: without nodes? stuffing against meetings



## By hand, before the run
What a node does in the papers: one thing only. The ruler is (2 omega)^2, the square of the bits
against far away, and "node" is the name for what is counted to get a square: a pair of bits.
It is never a thing that hops, is marked, or carries anything.
Two ways to have the square without a thing called a node:
 (S) STUFFING. A cell holds its bits in a row and a thing gets through them by wandering, a step
     forward or back. Wandering through n takes n^2 steps. Then the ruler is how long a thing
     stays, and what sits in a cell is flow times stay: cells near matter are stuffed.
 (M) MEETINGS. Nothing is added: the ruler counts how often two of the cell's bits meet, which
     goes as the square of the bits. "A lot going on in a cell" is then meant literally.
The test that separates them is whole numbers. With m things in a cell, each a bit with the
chance omega, the number of bits n scatters. Meetings: the mean of n(n-1) is m(m-1) omega^2, so
against far away exactly (2 omega)^2 for every m >= 2 (NodesSwell.pairs_coins). Stuffing: the
mean of n^2 is m(m-1) omega^2 + m omega, so against far away the ruler's slope in the field is
2m/(m+1), not 2.

## Set-up
 A  Wandering through a row of n cells (turned back at the near end), 20000 walks, n = 2, 5, 10.
 B  Exact means for m = 1, 2, 4, 16, 64, 1024 things a cell: ruler against far away at
    omega = 0.5005 (a weak field), by stuffing and by meetings; slope over Einstein's 2.

## Predictions
 N1  A: mean time n^2 within 2%.
 N2  B: stuffing gives slope over 2 equal to m/(m+1): 0.5, 0.667, 0.8, 0.941, 0.985, 0.999.
     Meetings give 1 exactly for every m >= 2.
 N3  So a vacuum with "the minimal amount" in a cell cannot have the ruler from stuffing: light
     would bend too little. Meetings can.

## Results
 N1  HELD. 3.992, 24.90, 99.57 (4, 25, 100).
 N2  HELD. Stuffing: slope over 2 = 0.500, 0.667, 0.800, 0.942, 0.985, 0.9995 for m = 1, 2, 4, 16,
     64, 1024. Meetings: 1.0005 for every m >= 2 (the 0.0005 is the square's own second order).
 N3  HELD as a consequence.
Lean: Stuffing.lean. Limits: one way of stuffing (a row, wandering); others not tried.
