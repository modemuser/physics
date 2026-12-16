# What the experiment tests do not cover

Counts: 46 of 102 established results have a test (`src/python/physics/tests/laws/test_established.py`); 39 of the 39 proven named laws have a test (`src/python/physics/tests/laws/test_laws.py`).
A test is a check that the package agrees with a statement, not a proof. Everything else is here: first the established results without a test,
then the named records without a test (all open), then the tests that cover only part of their established result or law.
The largest groups left: hollow established results (35, nothing yet to test), open named laws (85, nothing proven), qualitative theorems (escaped / evaded: 7).

## Established results without a test

| id | name | state | why not |
|---|---|---|---|
| H-002 | Distler-Garibaldi: no theory of everything inside E8 | escaped | state escaped: the framework sidesteps the theorem's hypotheses; a qualitative statement, no number to assert |
| H-003 | The mirror sixteens: 16 and 16-bar in E8 > D5 x A3 | escaped | state escaped: qualitative (chirality needs an extra choice); the count 248 = 45+15+60+64+64 it quotes is tested under H-076 |
| H-005 | Weinberg-Witten | evaded | state evaded: a theorem about QFT currents; qualitative, no number |
| H-006 | Coleman-Mandula (and Haag-Lopuszanski-Sohnius) | escaped | state escaped: tested in part both ways in the registry, no S-matrix in the framework; qualitative |
| H-007 | BCC is the unique lattice for the two-mode walk | undecided | state undecided: uniqueness of BCC needs a classification search over lattices (runs 1669), not a cheap check |
| H-008 | Collins et al.: Lorentz violation fine-tuning | hollow | state hollow: no result of the framework to test yet |
| H-012 | Real versus complex quantum theory (Renou et al.), quaternionic tests | filled | not in test_established.py: tested in tests/observer/quantum/test_real_vs_complex.py (Renou's T from the published functional on the package's pairs: 6 sqrt2 with one i for all walkers; the same strategy combined over the reals 4 sqrt2, under the published real bound 7.6605); Peres's quaternionic test not touched |
| H-017 | Neutrino theory of light: Pryce's objections | hollow | state hollow: no result of the framework to test yet; records exist (CRY-622, CRY-820) but no state filled |
| H-018 | Marolf: emergent gravity requires kinematic non-locality | hollow | state hollow: no result of the framework to test yet |
| H-022 | Koide relation and Brannen's angle 2/9 | undecided | state undecided: Koide's Q itself is tested (H-089, H-096); what is left is Brannen's phase 2/9, which is put in, and the pole-against-running mass question is open |
| H-023 | Collapse-model bounds and the "mark needs a meeting" claim | hollow | state hollow: no result of the framework to test yet |
| H-024 | PBR and Colbeck-Renner | hollow | state hollow: no result of the framework to test yet |
| H-027 | Landauer bound | undecided | state undecided: Landauer's bound is not derived in the package (the heat/entropy dictionary is, hinge-side, in space-time) |
| H-029 | Bekenstein bound and Bousso's covariant bound | hollow | state hollow: no result of the framework to test yet |
| H-030 | Witten on chiral fermions from Kaluza-Klein | escaped | state escaped: the theorem concerns zero modes on a compact manifold; the framework's chirality is by the chi, not by geometry; qualitative |
| H-037 | Deformed Lorentz transformations and the invariant k = pi/2 | hollow | state hollow: no result of the framework to test yet |
| H-039 | Dirac walk in 3+1 with an EM field: error order | hollow | state hollow: no result of the framework to test yet |
| H-040 | Landau levels and Hofstadter bands for a walk with link phases | part | needs the magnetic walk with link phases and its Hofstadter spectra (run 1659 and later); no lattice walk with a field in the package; the Cantor spectrum is untested even in the run |
| H-041 | Thirring automaton: bound states at zero coupling | hollow | state hollow: no result of the framework to test yet |
| H-043 | Experimental E8 mass ratios (Coldea, Amelin) | undecided | state undecided: needs measured neutron-scattering ratios of CoNb2O6 (Coldea, Amelin); the E8 ratios themselves are tested in H-042 |
| H-049 | Mixing angles and the neutrino mass sum | hollow | state hollow: no result of the framework to test yet; records exist (CRY-837, CRY-839, CRY-842) but no state filled |
| H-050 | Cosmological constant from counts (Sorkin; holographic count) | hollow | state hollow: no result of the framework to test yet |
| H-051 | Jacobson 1995: Einstein equation as an equation of state | hollow | state hollow: no result of the framework to test yet |
| H-052 | Verlinde's entropic force | hollow | state hollow: no result of the framework to test yet; records exist (CRY-737, CRY-833) but no state filled |
| H-053 | Padmanabhan's equipartition | hollow | state hollow: no result of the framework to test yet |
| H-054 | Logarithmic correction to area entropy | hollow | state hollow: no result of the framework to test yet |
| H-055 | Quasi-normal-mode area quantum (Hod, Dreyer) | hollow | state hollow: no result of the framework to test yet |
| H-056 | Immirzi parameter from entropy | hollow | state hollow: no result of the framework to test yet |
| H-057 | Black-hole evaporation time | hollow | state hollow: no result of the framework to test yet |
| H-058 | Myrheim-Meyer dimension of the causal order | undecided | state undecided: Myrheim-Meyer needs the ordering fraction of a causal-set sprinkling; a sampling run, not a cheap check |
| H-059 | Benincasa-Dowker action | hollow | state hollow: no result of the framework to test yet |
| H-060 | Swerves | hollow | state hollow: no result of the framework to test yet |
| H-061 | Loop quantum cosmology bounce density | hollow | state hollow: no result of the framework to test yet |
| H-062 | LQG area gap and the graviton propagator limit | hollow | state hollow: no result of the framework to test yet; records exist (CRY-826) but no state filled |
| H-063 | Regge calculus | hollow | state hollow: no result of the framework to test yet |
| H-066 | The photon as a pair of Weyl fermions | part | Maxwell on the pair at zero relative momentum is in Lean only; the S8 = -1 band as light and its helicities are not rebuilt in the package |
| H-068 | E10 / E11 programmes and their open problems | hollow | state hollow: no result of the framework to test yet |
| H-069 | U-duality groups E_n of 11D supergravity on T^n | hollow | state hollow: no result of the framework to test yet |
| H-070 | Heterotic string: E8 x E8 and SO(32) | hollow | state hollow: no result of the framework to test yet |
| H-071 | The two countings: 11 - n and n - 8 | hollow | state hollow: no result of the framework to test yet |
| H-072 | Swampland, de Sitter conjecture, landscape | hollow | state hollow: no result of the framework to test yet |
| H-073 | Axiomatic reconstructions of quantum theory | hollow | state hollow: no result of the framework to test yet |
| H-074 | 't Hooft's cellular automaton | hollow | state hollow: no result of the framework to test yet |
| H-075 | Connes' spectral standard model | hollow | state hollow: no result of the framework to test yet |
| H-077 | Fermion-doubling cures in QCA | hollow | state hollow: no result of the framework to test yet |
| H-078 | e12's tachyon-like simple roots | escaped | state escaped: statement about e12's Lie algebra roots (Truini et al.); the package has the lattice, not the Lie algebra |
| H-081 | e12's Serre relations and opposite-momentum partners | evaded | state evaded: statement about e12's Serre relations; the package has no Lie algebra |
| H-083 | Gravitational waves: two tensor polarisations at the speed of light | part | needs a wave law for the tensor band; none exists (the links' own rule radiates six states); only a put-in band |
| H-084 | Jackiw-Rebbi zero modes at a sign flip of the mass | filled | needs a run: zero modes of the walk at a sign flip of the mass (CRY-631, run 1660) on a lattice with a wall; the package has no lattice walk with a position-dependent mass |
| H-085 | Light and gravitational waves travel at the same speed | part | needs the tower's own tensor wave (H-083); the put-in band is not in the package |
| H-087 | Pair creation at a supercritical step and in a field (Klein, Schwinger | part | needs the lattice Klein-step transmission (exact wave matching) and the pair rates: a run, not a cheap check; the Schwinger factor is missing from the framework |
| H-088 | Radiation by an accelerated charge (Larmor) | hollow | state hollow: no result of the framework to test yet; records exist (CRY-666) but no state filled |
| H-090 | The quadrupole formula for gravitational radiation | part | needs a put-in tensor wave (run 1746) and a long run; the quadrupole formula is in Lean on the earlier layer only |
| H-092 | Unimodular systems and zonotope counts of a Coxeter orbit | hollow | state hollow: no result of the framework to test yet; records exist (CRY-704, CRY-711, CRY-713) but no state filled |
| H-097 | Quark mixing: the 2026 CKM fit | hollow | state hollow: no result of the framework to test yet; records exist (CRY-837, CRY-839, CRY-842) but no state filled |
| H-102 | Frame dragging by a rotating body (Lense-Thirring) | filled | only on the old map (EIN-079, run 1116); not computable from the package |

## Named laws (records with a name and no part_of) without a test

| id | name | state | why not |
|---|---|---|---|
| CRY-066 | Landauer's principle | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-070 | Einstein's equations, first order | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-071 | Einstein-Infeld-Hoffmann | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-072 | Fresnel's drag | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-073 | Lense-Thirring | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-074 | the quadrupole formula | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-077 | gravitational waves | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-079 | Friedmann | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-081 | cosmological redshift | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-082 | Hawking temperature | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-091 | Heisenberg | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-092 | Ehrenfest | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-094 | special relativity: the leading Lorentz defect and the full group | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-095 | Feynman's sum over paths: the action form and the limit | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-099 | gravity entangles two bodies | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-101 | Planck's constant: the value of the unit | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-103 | weight against inertia | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-104 | Reissner-Nordström | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-105 | Coulomb | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-106 | Maxwell's equations | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-107 | the Lorentz force | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-108 | fermion doubling (Nielsen-Ninomiya) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-110 | the laws of thermodynamics | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-112 | the first law of a horizon | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-113 | Unruh | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-114 | area over four | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-116 | Maxwell's demon | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-131 | the Big Bang | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-132 | heat death | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-133 | the microwave background | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-134 | dark energy | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-135 | dark matter | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-136 | Hubble's law | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-137 | the cosmological principle | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-138 | CP violation and the matter excess | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-139 | structure formation | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-140 | the Chandrasekhar limit | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-141 | inflation | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-142 | the arrow of time | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-143 | Einstein's equations in time | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-146 | Kerr | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-147 | the speed of gravity | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-148 | Birkhoff's theorem | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-151 | the photon | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-152 | the fine-structure constant | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-153 | pair creation | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-155 | the strong force | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-156 | the Higgs | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-157 | generations and mixing | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-158 | the atomic nucleus | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-159 | Aharonov-Bohm | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-162 | Pauli exclusion | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-163 | spin and statistics | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-164 | tunnelling | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-165 | the hydrogen atom | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-166 | degeneracy pressure | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-167 | Planck's law | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-170 | Bell's loopholes: what the model drops | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-172 | the harmonic oscillator | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-173 | Galileo's inertia: bodies and packets | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-175 | the second law in time | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-176 | Hawking evaporation | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-177 | Boltzmann's distribution | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-178 | the holographic bound | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-179 | the information puzzle and the Page curve | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-180 | singularities and what replaces them | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-181 | the measurement problem | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-182 | the Bekenstein bound | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-183 | the Margolus-Levitin bound | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-344 | the weak mixing angle (sin^2 theta_W) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-345 | the strong coupling constant (alpha_s) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-346 | the electron-to-proton mass ratio (m_e / m_p) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-347 | charged lepton mass ratios (m_mu / m_e, m_tau / m_e) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-348 | quark mass ratios (m_u, m_d, m_s, m_c, m_b, m_t) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-349 | neutrino mass-squared ratios | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-350 | CKM quark mixing angles and CP phase | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-351 | PMNS neutrino mixing angles and CP phase | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-352 | W-to-Z and Higgs-to-Z mass ratios (m_W / m_Z, m_H / m_Z) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-353 | the electroweak hierarchy and Higgs self-coupling (v_EW / M_Pl, lambda | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-354 | the gravitational coupling constant (alpha_G) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-355 | the strong CP angle (theta_QCD) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-356 | the cosmological constant in Planck units (Lambda l_Pl^2) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-357 | the baryon-to-photon and dark-matter ratios (eta_B, Omega_DM / Omega_b | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-358 | the number of fermion generations (N_gen = 3) | open | no proven record (status open): nothing earned to check; a target the framework has not reached |
| CRY-460 | proton stability and doublet-triplet splitting | open | no proven record (status open): nothing earned to check; a target the framework has not reached |

## Tested, but only in part (what the test leaves out)

| id | name | not covered |
|---|---|---|
| H-001 | Kochen-Specker sets on E8's 120 lines | NOT tested: the literature's 9-basis 34-ray core (registry: not reproduced). |
| H-009 | Photon-speed bounds from gamma-ray bursts | The quadratic bound (a cube-side scale) is NOT tested. |
| H-010 | Bell / CHSH, loophole-free tests, superdeterminism | NOT tested: loopholes, settings from independent processes. |
| H-011 | Tsirelson bound and information causality | Information causality is NOT tested. |
| H-013 | Equivalence principle (MICROSCOPE) | The walk's own inertia factor m cot m and the 1e-15 bound are NOT tested. |
| H-015 | Cavity anisotropy of the speed of light | The 1e-17 cavity bound is NOT tested. |
| H-019 | Bombelli-Henson-Sorkin: discreteness without symmetry breaki | NOT tested: the boost-covariance of CRY-810 (Lean). |
| H-020 | sin^2 theta_W = 3/8 and proton decay | The running to 0.231, the unification scale and the proton lifetime are NOT tested. |
| H-021 | Number of light neutrino types | The old reading's four copies of a sixteen are not a structure of these labels; which families are light, heavy or sterile is NOT tested (put in). |
| H-025 | Gleason and the Born rule on 120 lines | Positivity of M and the Born rule are NOT tested. |
| H-028 | Hawking temperature and Bekenstein-Hawking entropy | NOT tested: any thermal spectrum, the entropy rebuilt on the new crystal. |
| H-033 | Klein step: plateau width | R + T = 1 is NOT recomputed. |
| H-044 | E8 root counts, theta series, Weyl group, H4 fold | NOT tested: the 40 Witting rays and the H4 fold. |
| H-046 | Cosmological billiards | The chamber volume and the chaos of the billiard are NOT tested. |
| H-047 | E10 level decomposition against 11D supergravity | Imaginary roots (level 3 and above) are NOT tested. |
| H-048 | Anomaly-derived hypercharges (Lohitsiri-Tong) | The Lohitsiri-Tong direction (x^3 + y^3 = z^3) is NOT tested. |
| H-004 | Nielsen-Ninomiya, and the Weyl points of the BCC walk | The framework does NOT evade the theorem (the doublers are present). The tick's seven spin-1 nodes are NOT tested. |
| H-067 | Truini-Marrani-Rios-Irwin: e12 with e8 internal | Their Lie algebra and charge assignment are NOT tested. |
| H-076 | Octonionic and E8 constructions of the Standard Model | NOT tested: the extra input a chiral spectrum needs; Yukawas and masses. |
| H-080 | The perihelion advance (PPN beta = 1) | GR has PPN beta = 1: the perihelion advance per orbit of the shares' geodesics is 6 pi M/p (to relative 1% at M/p = 1e-3, for e = 0.1, 0.3, 0.6) and NOT 7/6 of it (beta = 1/2). |
| H-082 | Three different family masses | The quarks are NOT tested. |
| H-086 | Kaluza-Klein: a metric with one hidden direction gives gravi | That the vector part acts as an electromagnetic potential is NOT tested. |
| H-098 | Brill-Lindquist data for two bodies at rest | The interaction-energy coefficient (1/4 vs 1/2, CRY-916) is NOT tested. |
| CRY-069 | Einstein's equations at rest | Computed symbolically (sympy) from the metric for a polynomial U at a rational point; the tensor G_ij formula is NOT tested. |
| CRY-088 | Dirac | The 16-dimensional gamma matrices of the Lean file are NOT rebuilt. |
| CRY-093 | Noether | R8 and V* do not commute (CRY-705) is NOT tested. |
| CRY-096 | Born's rule | Positivity (E10 projections) and the Born rule itself are NOT tested. |
| CRY-102 | no cloning | Exact Fractions; the tick's pair of ticks being such a U is NOT rebuilt. |
| CRY-150 | antimatter | The 8D Clifford-walk charge conjugation (+E to -E) is NOT tested. |
| CRY-154 | the weak force | Part: on each family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice) exactly 8 roots carry weak isospin T3 = +-1/2 (left-handed doublets: 6 quarks, 2 leptons) and 7 carry T3 = 0 (the right-handed singlets; no right-handed neutrino in the fifteen), with sum T3 = 0 and sum T3^2 = 2; the su(2)_L algebra and its Casimir 3/4 from the Chevalley-Tits matrices are NOT rebuilt. |
