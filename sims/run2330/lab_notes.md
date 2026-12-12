# Run 2330: one coupling read twice: what is left of the nuclear force's strengths and ranges
## Searched
registry 'saturation', 'Yukawa range', 'meson', 'pion mass', 'scalar vector', 'nuclear matter', 'Fermi momentum': only
CRY-NEW-112 (run 2329) on point; CRY-1993 (the walk's shells 2, 8, 20, 28, 50, 82 need r_v = g_v/g_s in [0.80, 0.85],
both put in); CRY-2012 (candidates for r_v from alpha, omega; by hand: one field read by two densities with one coupling
gives V/|S| = rho_B/rho_s > 1, no binding). Spin: CRY-766, CRY-1949, CRY-1950 (spin lives at the place, the sixteen's
two modes, not in E8's labels; for bulk binding it enters only as the count four a place).
New here: the vector and the scalar as the rank-1 and rank-2 parts of ONE exchange along b, with one coupling.
## Put in
- One coupling g along b for both ranks; each rank carries its own mass (m_v rank 1, m_s rank 2), on a Yukawa kernel
  e^{-m r}/r (the walk's static kernel of a massive exchange; its form on the net not computed here).
## Predicted (by hand from run 2329's factors 1 and -3/4)
R1. V(r) = (g^2/r)(e^{-m_v r} - (3/4) e^{-m_s r}): repulsive at short range for ANY masses (1 > 3/4: the core is
    forced); an attractive tail iff m_s < m_v; the zero at r0 = ln(4/3)/(m_v - m_s).
R2. At equal masses there is no binding anywhere (CRY-2012's 'no binding', now with the factor 1/4).
R3. In bulk (volume integrals 4 pi g^2/m^2) the nucleons bind iff m_v/m_s > 2/sqrt3 = 1.1547.
R4. The walk's shells (r_v in [0.80, 0.85], CRY-1993) read r_v = (4/3)(m_s/m_v)^2, so m_v/m_s in [1.252, 1.291]:
    one number decides the core, the binding and the shells. Guide only (not a result): the measured omega/sigma is
    783/(400 to 550) = 1.42 to 1.96.
## Results (matter.nucleon_force: scalar_over_vector, potential, core_radius, binds_in_bulk, vector_over_scalar_depth;
## test_nucleon_force.test_one_coupling_read_twice_forces_the_core_and_leaves_one_ratio)
- R1 HELD: repulsive at r = 0.01 in all four cases; attractive tail exactly when m_s < m_v (1.2, 1.5: yes; 1, 0.8: no);
  the sign change at ln(4/3)/(m_v - m_s) (1.4384, 0.5754 for m_v = 1.2, 1.5).
- R2 HELD: at equal masses V > 0 everywhere.
- R3 HELD: bulk binding switches at m_v/m_s = 2/sqrt3 = 1.1547.
- R4: the shells' window is m_v/m_s in [1.2524, 1.2910] (r_v 0.85 and 0.80 at its ends). Guide only.
## What it says
With one coupling along b, read at rank 1 and rank 2, the nuclear force's shape is forced: a repulsive core at any
masses, and binding only if the scalar reaches further than the vector. Of 'strengths and ranges' one ratio is left,
m_v/m_s, and the overall scale. Nothing was fitted, and the ratio is NOT to be chosen from the shells: it is the next
question for the framework (which exchange carries each rank, and its mass).
## By hand, not run
If the rank-2 part were two rank-1 quanta exchanged together, its kernel would be the square, range halved, m_s = 2 m_v:
no tail, no binding. So if the framework binds nuclei this way, the scalar is a quantum of its own.
## Limits
The Yukawa form of a massive exchange on the walk is assumed, not computed. Spin not included (it enters bulk binding
as the count four a place).
