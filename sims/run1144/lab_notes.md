# Run 1144: two labellings of the same ten: paper III's rule in time against the count-down in time

Paper III (sec. "Gravity reads the difference, squared"): ten potentials Psi of a
source's energy, momentum and stress, each obeying the wave rule, with no divergence; h = 4 Psi - 2 eta tr Psi;
that is Einstein at first order (Linear.einstein_first_order). There the field U itself waves.
Run 1143 (count-down in time): the shares do not wave; they obey the plain rule at each instant; what moves
forces the flow; only two of the five wave.
Claim: the two differ by a relabelling of positions and times, h -> h + d xi + d xi, which changes no link length.

## Predictions (before the algebra and the Lean)
W0. Lean: twice the linearised Ricci tensor of a pure relabelling, h_mn = d_m xi_n + d_n xi_m, is zero for any
    xi (Relabel.ricci2_relabel); so adding one changes nothing (ricci2_relabel_invariant).
W1. A wave of the field in paper III's labelling, Psi_00 = f(t - z)/4, must by "no divergence" come with flow
    Psi_0z = -f/4 and tensor entry Psi_zz = f/4, i.e. h = f k k with k = (-1, 0, 0, 1). Its whole curvature
    (all components of the linearised Riemann tensor, not only Ricci) is zero: it is a relabelling. Nothing waves.
W2. The general plane wave of that labelling along z: Psi_mn = A_mn f(t - z), ten amplitudes, four tied by "no
    divergence", six left. The linearised Riemann tensor depends on them only through two numbers,
    A_xx - A_yy and A_xy. The other four are relabellings. These two are run 1143's two of the five.

## Results
W0. Held (Relabel.lean): ricci2_relabel, ricci2_add, ricci2_relabel_invariant; field_wave_is_relabelling,
    field_wave_flat.
W1. Held: no nonzero component of the linearised Riemann tensor.
W2. Held: six amplitudes left (A11, A12, A13, A22, A23, A33); the curvature holds only A11 - A22 and A12.

## What it means
Paper III's waves of the field and the count-down's shares that do not wave are two labellings of the same ten
numbers. They differ by a relabelling, which changes no curvature and no link length. What can be measured is
two numbers in both.
Not shown: that for a given source near at hand the two labellings differ by a relabelling and nothing else.
Both satisfy the same first-order equations with the same source; the share labelling's general first-order
solution is not written out. Second order not touched.
