# Run 1142: the count-down's limits: size and sign, flow, matter, the body



## Correction first
Run 1141's five-number leftover is, for one field U = 2u, paper III's own eq. (ricci),
R_ij = (U dd U - 3 dU dU + delta |grad U|^2)/(8 alpha omega), already in Lean (RicciGeneral.ricci_ij_U), and
paper III's Repair.repair_second_order already proves that h = U^2/2 delta - 4 chi cancels it exactly at second
order. So the "size and sign" check asked for is an existing theorem; I had not looked. New in run 1141: two
independent shares (symmetric form with the product alpha omega), "exactly when each share obeys the plain
rule", and the counting. Lean line added tying the forms (CountDown.leftover_is_paper_ricci).

## Predictions (before the computer algebra)
F1. Flow. Solid with offsets F of the step count: ds^2 = -N^2 (dt + F.dx)^2 + L^2 dx^2, N = alpha/omega,
    L = (2 omega)^2, any alpha(x), omega(x), first order in F. The three mixed equations are
      R_0i - F_i R_00 = k d_j [ (alpha^3/omega^5) (d_j F_i - d_i F_j) ],  k a function of the shares alone:
    the flow's steady equation of FlowInField.lean (weight alpha^3 / 4 omega^5), now from the top and exact in
    the shares. (The F_i R_00 term is the relabelling t -> t + f and vanishes when the shares obey the plain rule.)
M1. Matter. The energy equation reads G_tt / N^2 = - lap(omega) / (4 omega^5): omega alone, no alpha. So
    matter at rest of density rho is the source of the omega share: lap(omega) = -32 pi rho omega^5.
B1. The body (Lean). A body's phase along a link is its mass times the link's length, the link being one of
    the solid's: phase per tick  -m sqrt(N^2 - L^2 v^2). Then energy and momentum obey
    E^2 = N^2 m^2 + (N/L)^2 p^2, which is the lattice law's small-angle form with mass angle m L and dwell
    cosine N/L (paper II). With the full table and the flow: -(E/N)^2 + h(p + E F, p + E F) + m^2 = 0.

## Results
F1. Held exactly (flow1142.py, any alpha, omega, F; first order in F):
      R_0i - F_i R_00 = (1 / (32 alpha omega)) d_j [ (alpha^3/omega^5) (d_j F_i - d_i F_j) ].
    So the flow's steady equation with the weight alpha^3/omega^5 (FlowInField.lean's alpha^3/4 omega^5) is the
    solids' three mixed equations, exact in the shares.
M1. Held exactly: G_tt / N^2 = - lap(omega) / (4 omega^5). No alpha. Matter at rest is the source of omega.
B1. Held (CountDown.lean): link_energy, link_shell, link_shell_lattice_form, shell, shell_no_flow,
    shell_two_shares. A body whose phase is mass times the length of its link has E^2 = N^2 m^2 + (N/L)^2 p^2,
    the small-angle form of paper II's law (dwell cosine N/L, mass angle m L).

## Where the count-down now stands (steady fields)
Top: ten numbers a solid; solids close up outside matter.
  two alike in all directions  -> each share obeys the plain rule; matter is the source of omega    (paper I)
  three mixed                  -> the flow's weighted-curl equation, weight alpha^3/omega^5           (paper III, sec. 4)
  five not alike               -> tracefree[dd(alpha omega) - 4 sym(d alpha d omega)]; zero for one
                                  body; for pairs repaired by the tensor count (Repair.lean)          (paper III)
  one link of a solid          -> the body: phase = mass x link length -> paper II's law (small angles)
Still open: fields that change in time; second order in the flow; the lattice law's sines (exact form) from
the link picture; inside matter beyond the energy equation (needs the matter's stress); the six-cell reading on
the lattice's own links.

## Lean for run 1141's curvature step (RicciShares.lean, written by a sub-agent, checked by me)
From the definition of the Ricci tensor over a field with commuting derivations: R_00, R_0i = 0, R_ij, the trace,
and "R_00 = 0 and trace = 0 exactly when both shares obey the plain rule" (shares_vacuum_scalar_iff); reduces to
paper III's formula for one field (ricci_ij_shares_counts). All formulas as predicted, none corrected.
Still by computer algebra only: F1 (flow) and M1 (matter).
