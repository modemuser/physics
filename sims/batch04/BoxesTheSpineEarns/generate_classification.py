"""Generate notes/batch4/BoxesTheSpineEarns.json and notes/batch4/BoxesTheSpineEarns.md
from the full inventory of non-whole named boxes in registry/results/crystal.jsonl."""

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import registry  # noqa: E402


# Classification table for every non-whole named record in crystal.jsonl (89 total).
# Schema per F1: {id, name, current_status, proposed_standing, bucket, theorem_or_record, what_is_missing}
# bucket is one of: 'a', 'b', 'c', 'd'
# proposed_standing is one of: 'whole', 'in part', 'open'
CLASSIFICATIONS = {
    "CRY-013": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-625 (Physics/Particles/Sixteen.up_bijOn, down_is_odd); Physics/Particles/Sixteen.charge_counts, sixteen_sums; CRY-808 (Physics/Particles/ChargesFromAnomalies); CRY-827 (Physics/Matter/MassKeepsCharge); MAT-055 (old map)",
        "what_is_missing": "Deriving the charge weights (-1/3,-1/3,-1/3,1,0) and colour/weak naming without putting them in (MAT-055 is on the old map; CRY-808 shows anomaly sums on the complete 16 select nothing; CRY-764 uses mirror-symmetry instead of weak blindness), plus the left-handed convention.",
    },
    "CRY-066": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (computed: 1 bit at omega=1/3 in limit, 2 whole ticks finite, under (R))",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858 second read & Lean) plus counts that change in time / finite-register coupling to a tick bath (the tick is orthogonal on R^8, not a finite-set bijection; CRY-740).",
    },
    "CRY-070": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-759 (Physics/Gravity/EinsteinFirstOrderFromTheShares.einstein_first_order_from_the_shares); CRY-792 (Mixed/Gravity/EinsteinFirstOrderTied.first_order_is_the_derivative)",
        "what_is_missing": "Only the static shares direction h = 2U diag(1,1,1,1) is proven; missing time-dependent and off-diagonal perturbations h_{mu nu} in harmonic gauge and wave equations for moving sources (EIN-059/060 are on the old map).",
    },
    "CRY-071": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-36 (EIN-059..068 on old map only; CRY-793, CRY-818, CRY-833 static two-body stress)",
        "what_is_missing": "Waits on (c) counts that change in time (dynamical field law for moving bodies beyond static holding stress and old-map linearisation).",
    },
    "CRY-072": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-762 (Physics/Gravity/FresnelDragFromTheBoost.fresnel_drag_from_the_boost)",
        "what_is_missing": "Lean proves velocity addition (C + v)/(1 + Cv) with slope 1 - C^2 = 1 - 1/tau^2 for coordinate light speed C(U) in a boosted static field region, which is a neighbour: missing a moving dielectric medium and coupling the coordinate-tick speed (1/2) to the lattice (T, x) boost (sqrt3/2).",
    },
    "CRY-073": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-36 (EIN-079 on old map only; run 1116 computed)",
        "what_is_missing": "Waits on (c) counts that change in time (dynamical rotating source / gravitomagnetic flow on the clean crystal).",
    },
    "CRY-074": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-36 (EIN-086 on old map only); CRY-729 (computed: source stress radiates quadrupole power with put-in wave law)",
        "what_is_missing": "Waits on (c) counts that change in time (a linear wave law of the tower's own for two helicity-2 modes and dynamical radiation; CRY-730 found 6 states 2:2:1 without put-in cross terms).",
    },
    "CRY-077": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-42 / negative-results; CRY-653, CRY-659, CRY-667, CRY-729, CRY-730 (computed)",
        "what_is_missing": "Waits on (c) counts that change in time: no linear wave law of its own for two helicity-2 modes was found at E12, E13, or E14 (CRY-730 requires putting in the coupled tensor cross terms and trace-reversed source).",
    },
    "CRY-079": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (COS-059 on old map)",
        "what_is_missing": "Waits on (c) growth and counts that change in time (dynamical homogeneous isotropic expansion and Friedmann equations on the tower/stack).",
    },
    "CRY-081": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (COS-059 on old map)",
        "what_is_missing": "Waits on (c) growth and counts that change in time (stretching of light in a growing/expanding net).",
    },
    "CRY-082": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-739 (Mixed/Gravity/GravityPremisesOnTheTower.tower_surface_gravity, tower_hawking_temperature); CRY-791 (Mixed/Gravity/SurfaceGravityFromTheShares.surface_gravity_as_a_limit); CRY-858 (computed under (F))",
        "what_is_missing": "Lean earns kappa = lim N a = 1/(4M) as a formula limit only; waits on (c) temperature and a crowd (CRY-858) and deriving a thermal spectrum / Euclidean period 2 pi/kappa without assuming (F).",
    },
    "CRY-091": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-821 (Physics/SpaceTime/HeisenbergLimitOnTheRing.heisenberg_from_the_ring, heisenberg_from_the_ring_sigma); CRY-754 (Physics/SpaceTime/HeisenbergOnTheWalk.heisenberg_on_the_walk); CRY-800 (UncertaintyOfSupports); CRY-811 (HeisenbergNumber)",
        "what_is_missing": "CRY-821 proves sigma_x sigma_p >= 1/2 on the 1D ring with circular momentum spread sigma_p^2 = (1-s)/s at fixed finite support; missing: Lean proof that (1-s)/s matches ordinary momentum variance <p^2> - <p>^2 for narrow states (currently by hand), scaling-support states, and the spatial uncertainty bound on the 4-link net.",
    },
    "CRY-092": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-755 (Physics/SpaceTime/EhrenfestOnTheRuleLemma.ehrenfest_plancherel_lemma); CRY-771 (Mixed/Gravity/EhrenfestWithField.ehrenfest_force_tower); CRY-801 (Mixed/SpaceTime/EhrenfestManyTicks.ehrenfest_many_ticks)",
        "what_is_missing": "CRY-801 uses an abstract free step F commuting with K (only the rest tick DP.U0 qualifies; moving Utick satisfies K U = U^T K), gives O(t) remainder on <sin p> with bond weights a_x, and lacks the continuum limit d<p>/dt = -<grad V>.",
    },
    "CRY-094": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-599 (Reached/TargetsAttachSecond.boost_invariant, boost_defect); CRY-747 (LorentzBoostOnTheWalk); CRY-810 (Reached/LorentzBoostOfSolutions.lorentz_boost_of_solutions); leading defect in CRY-748 (CRY-168)",
        "what_is_missing": "The leading quartic defect on the rule in time is proven in CRY-748 (earning CRY-168); missing for CRY-094 are 3D rotations of walk states / full Lorentz group SO^+(1,3), boosted wave packets of fixed mass, and deciding which walk carries massive particles (spine/lorentz.md).",
    },
    "CRY-095": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-606 (Physics/SpaceTime/SumOverPathsOnLinks.tower_sum_over_paths)",
        "what_is_missing": "CRY-606 covers only real scatter link-weights; missing complex action phases e^{iS} on links (waits on (c) charge as a source of turns CRY-814/859 and the one i CRY-860) and the continuum path-integral limit.",
    },
    "CRY-096": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-627 (Physics/Particles/E8DiscreteGleasonBornRule.E8_DiscreteGleason_KochenSpecker_And_CoilBornRule)",
        "what_is_missing": "Only the E8 Gleason quadratic form and p=2 on the 30-tick coil are earned bottom-up on CRY-627; positivity of M (E10MultiShellBornPositivity sits in Physics/), canonical complex structure (CRY-860), and Born frequency/actualisation wait on (c) what a reading is (CRY-777, CRY-181).",
    },
    "CRY-099": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) counts that change in time / dynamical gravitational back-reaction of quantum superpositions (U = M/rho in CRY-775 is static and classical).",
    },
    "CRY-101": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-600 (Reached/TargetsAttachSecond.F_periodic_a..nu, F_period_nu, ωT_not_homogeneous)",
        "what_is_missing": "CRY-600 proves 2 pi periodicity (unit of turn) and scale-breaking; missing (d) the value of hbar in laboratory units (lattice spacing a and step time in SI units).",
    },
    "CRY-103": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-828 (Mixed/Gravity/WalkMovesByTowerH.walk_force_at_rest, walk_inertia_at_rest); CRY-825 (computed m cot m); CRY-787 earns CRY-160 for H_m",
        "what_is_missing": "CRY-828 proves the rest force and m cot m inertia ratio along a 1D line for H_walk = N arccos(cos m cos q), and CRY-825 failed to make a unitary walk fall at non-integer 1/N; missing 3D walk dynamics and forced turn-rule no-go (QUA-136) on the tower.",
    },
    "CRY-104": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-859 (computed: Reissner-Nordstrom from psi^2 = (2 omega)^2 - tau^2, N psi^2 = 4 alpha omega + tau^2, A_t = 2 tau/psi^2)",
        "what_is_missing": "Waits on (c) charge as a source of turns (CRY-859 second read, deriving the charged ruler/clock rule psi^2 = (2 omega)^2 - tau^2, and Lean formalisation such as Queue D2 ReissnerNordstromAtRest).",
    },
    "CRY-105": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-750 (Mixed/Gravity/MeanValueToLaplaceOnTheNet.mean_value_to_laplace); CRY-795 (Mixed/Gravity/GaussOnTheNet.gauss_on_the_net); CRY-859 (computed)",
        "what_is_missing": "CRY-750 and CRY-795 apply to neutral link counts (not electric charge); waits on (c) charge as a steady source of turns (CRY-859 second read) and a Lean proof tying link turns to the BCC balance, repulsion sign, and 1/r^2 off-axis far field (Queue D3 CoulombFromTheBalance).",
    },
    "CRY-106": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-805 (Physics/Matter/MaxwellFromTheTick.maxwell_from_the_tick); CRY-602 (Physics/Matter/LightFromSpinOne); CRY-820, CRY-859 (computed)",
        "what_is_missing": "CRY-805 proves vacuum Maxwell equations at leading order only (false beyond leading order; one plane wave at a time); waits on (c) charge as a source of turns (CRY-859) for Gauss's law with charge and Ampere's law with current, and settling the light-band reading (CRY-820).",
    },
    "CRY-107": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-619 (part_of CRY-107, computed); CRY-859 (computed: packet acceleration, q E cot m, Landau levels on V*)",
        "what_is_missing": "Computed only (fill_level == 1 in crystal.jsonl, zero Lean theorems on tower objects); waits on (c) charge as a source of turns (CRY-859 second read), decoupling light from charge, closing the back-reaction loop, and Lean formalisation.",
    },
    "CRY-108": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-636 (computed: forward block matches Weyl walk, net chirality zero); CRY-765 (Physics/SpaceTime/WeylPointsInPairsOnTheTick.weyl_points_in_pairs, neighbour)",
        "what_is_missing": "CRY-765 proves zero sum of the three-form -cos(2 p_1) over S_32 and S_16 (a neighbour, not local Weyl-node Berry/Hamiltonian chiralities); missing a Lean theorem for the node chiralities and Nielsen-Ninomiya theorem on the walk, and reconciling the two discrepancies with Bisio et al. (CRY-636).",
    },
    "CRY-110": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (computed: 0th/1st/2nd laws from crowd definition); Physics/Thermo/CrowdTemperature.lean (unregistered in crystal.jsonl)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858 second read & adoption) plus dynamical mixing / 2nd law in time without assuming (R) on a single reversible map.",
    },
    "CRY-112": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-739, CRY-791 (part_of CRY-082: kappa = 1/(4M) limit on tower shares); CRY-858 (computed under (F)); WAL-030/050 (old map)",
        "what_is_missing": "CRY-739 and CRY-791 earn the surface-gravity limit kappa = 1/(4M) under CRY-082 (Hawking temperature), not an area/first-law differential dM = (kappa/8 pi) dA = T_H dS on the tower; waits on (c) temperature and a crowd (CRY-858) and deriving T_H and horizon area-entropy laws without assuming (F) or old-map weights.",
    },
    "CRY-113": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (near-sphere a/(2 pi) under (F); flat-space Unruh not reached)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858) and deriving the Rindler/Unruh thermal spectrum in flat space from the walk/one-i vacuum (CRY-860).",
    },
    "CRY-114": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "Physics/Thermo/CrowdTemperature.S_eq_area_div_four, bekenstein_hawking_integration (pure Mathlib calculus, zero tower objects, unregistered); CRY-858 (computed under (F)); WAL-050/051 (old map)",
        "what_is_missing": "CrowdTemperature.lean proves only the pure-Mathlib integration dS/dM = 8 pi M -> S = A/4 taking T_H = 1/(8 pi M) and A = 16 pi M^2 as arbitrary real hypotheses (no tower objects); waits on (c) temperature and a crowd (CRY-858) and deriving T_H and horizon microstate counting on tower objects without assumption (F).",
    },
    "CRY-116": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (computed under (R)); WAL-211 (old map)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858) plus counts that change in time / clean-crystal finite-register Maxwell-demon cycle (Landauer CRY-066).",
    },
    "CRY-131": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-16 (CRY-341 E10 billiard)",
        "what_is_missing": "Waits on (c) growth and counts that change in time (dynamical initial singularity / bounce from the stack/E10).",
    },
    "CRY-132": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (notes clash: all ticks marked has minimal entropy, most at alpha = omega)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858), growth, and counts that change in time.",
    },
    "CRY-133": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858), growth, and photon decoupling / bound state.",
    },
    "CRY-134": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (CRY-781 boost is rank-1 along a null direction, not 3D expansion)",
        "what_is_missing": "Waits on (c) growth and counts that change in time (dynamical vacuum energy / accelerated 3D expansion).",
    },
    "CRY-135": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-08, HL-09 (CRY-213, CRY-229, CRY-461 E8 extra multiplets / fourth copy)",
        "what_is_missing": "Waits on (c) amounts on the Higgs-shaped roots / dynamical mass and stability of E8's dark/extra sector plus cosmological growth.",
    },
    "CRY-136": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (COS-059 on old map)",
        "what_is_missing": "Waits on (c) growth and counts that change in time.",
    },
    "CRY-137": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-803 (Physics/SpaceTime/HomogeneousAndIsotropic.symmetries_of_the_tick)",
        "what_is_missing": "CRY-803 proves shift invariance and 24-link-permutation symmetry of scatter(towerNet), while V* has only Klein-group covariance; waits on (c) continuous isotropy and a cosmological state of the universe / growth.",
    },
    "CRY-138": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-838 (chiral M+ from 1 walker per chi); CRY-461 (Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP)",
        "what_is_missing": "Waits on (c) counts that change in time (out-of-equilibrium dynamics), temperature and a crowd (CRY-858), and amounts on the Higgs-shaped roots (CP violation).",
    },
    "CRY-139": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) growth and counts that change in time (dynamical gravitational instability).",
    },
    "CRY-140": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) many identical walkers, a bound state, and dynamical gravity (counts that change in time).",
    },
    "CRY-141": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) growth and counts that change in time.",
    },
    "CRY-142": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-080 (E9 non-return is whole); CRY-858 (2nd law as counting under (R))",
        "what_is_missing": "Waits on (c) counts that change in time, growth, and temperature and a crowd (CRY-858): dynamical arrow of time and mixing (CRY-858 explicitly notes 'the arrow as dynamics' is not reached).",
    },
    "CRY-143": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-36 (EIN-059/060 on old map only)",
        "what_is_missing": "Waits on (c) counts that change in time (full time-dependent Einstein field equations on the clean crystal).",
    },
    "CRY-146": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "HL-36 (EIN-079 on old map only)",
        "what_is_missing": "Waits on (c) counts that change in time (stationary rotating black-hole / dark-hole metric on the clean crystal).",
    },
    "CRY-147": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-794 (Physics/SpaceTime/SpeedOfGravityOnTheNet.no_influence_outside_the_cone, neighbour)",
        "what_is_missing": "CRY-794 applies only to scatter differences on the net (explicitly a neighbour: counts hop diffusively via T, not scatter, and no tensor wave exists); waits on (c) counts that change in time (a dynamical wave equation for N, psi, or helicity-2 modes).",
    },
    "CRY-148": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-188, CRY-749 (static radial harmonic)",
        "what_is_missing": "Waits on (c) counts that change in time (uniqueness of time-dependent spherically symmetric field solutions).",
    },
    "CRY-150": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-629 (Physics/SpaceTime/TitsShift.matter_split_and_s6_unique); CRY-760 (AntiparticleSameMassOnThePair); CRY-812 (AntimatterOnePair); CRY-827 (MassKeepsCharge); CRY-838 (OneWalkerPerChi); CRY-832 (computed)",
        "what_is_missing": "CRY-812 shows no k-independent linear charge survives on the massive pair (sin 2m != 0); waits on (c) charge as a source of turns (CRY-859), joining the walk's conjugation (CRY-832) to the 16's charges in Lean, and dynamical pair creation (CRY-153).",
    },
    "CRY-151": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-805 (MaxwellFromTheTick, part_of CRY-106: classical leading-order vacuum Maxwell on S8=-1); CRY-820 (computed reading of S8=-1 helicity +-1 band as light); CRY-622 (part_of CRY-151, superseded by CRY-631/CRY-820); CRY-804 (PhotonOnTheTick, Rev=-1 scalar+vector sector, not light)",
        "what_is_missing": "No earned Lean theorem in the physical light sector (CRY-622 is superseded and CRY-804 sits in the wrong Rev=-1 scalar+vector sector; CRY-805 gives classical vacuum Maxwell on S8=-1 while identifying that band as light is a reading in CRY-820); waits on (c) charge neutrality (CRY-859 currently charges S8=-1 too) and photon quantisation/interactions.",
    },
    "CRY-152": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-837, CRY-840 (computed: induced coupling excluded)",
        "what_is_missing": "Needs (d) the gauge coupling at unification (approx 1/39 to 1/42), masses of E8's further content, and RG running down to low energy (CRY-837, CRY-840).",
    },
    "CRY-153": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-666 (part_of CRY-153, computed 1D Klein/Schwinger/X-vertex with antisymmetry put in)",
        "what_is_missing": "Computed only in 1D with antisymmetry put in (fill_level == 1 in crystal.jsonl, zero Lean theorems); waits on (c) many identical walkers, counts that change in time (creation/annihilation of walkers), charge as a source of turns (CRY-859), and Lean formalisation.",
    },
    "CRY-154": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-630 (Physics/Particles/Copy1GaugeAlgebra.E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras); Physics/Particles/GaugeAnomaliesAndChirality",
        "what_is_missing": "Only the chiral su(2)_L Chevalley algebra on copy 1 is proven; missing dynamical gauge interactions, W/Z mass generation / EWSB (waits on (c) amounts on the Higgs-shaped roots), and (d) weak coupling running.",
    },
    "CRY-155": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-436 (Physics/Particles/Copy1GaugeAlgebra su(3)_c algebra, target_lean on CRY-155)",
        "what_is_missing": "Waits on (c) a bound state (confinement / colour-singlet hadrons) and dynamical non-abelian gauge dynamics on the walk, plus (d) running alpha_s.",
    },
    "CRY-156": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-827 (Physics/Matter/MassKeepsCharge.higgs_weight); CRY-853 (Physics/SpaceTime/FourCopiesAndFourLinks.twelve_neutral_higgs); CRY-457 (Physics/HiggsAndPhoton V_YM >= 0 no-go)",
        "what_is_missing": "Structural Higgs doublet weight, 12 neutral Higgs-shaped roots, and tree V_YM >= 0 EWSB no-go are proven; waits on (c) the amounts on the Higgs-shaped roots and a dynamical symmetry-breaking vacuum.",
    },
    "CRY-157": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-216, CRY-250, CRY-254, CRY-809 (ThreeFamiliesCount), CRY-838 (OneWalkerPerChi), CRY-853 (FourCopiesAndFourLinks); CRY-839..851 (computed)",
        "what_is_missing": "Three alike and a fourth apart is proven in Lean; waits on (c) why copy 4 is heavy and the amounts on the Higgs-shaped roots breaking P = s_7 s_8 differently for up-type and down-type.",
    },
    "CRY-158": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) a bound state, many identical walkers, and the strong force (CRY-155).",
    },
    "CRY-159": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-807 (Mixed/Matter/AharonovBohmOnTheLinks.aharonov_bohm_on_the_links, with put-in CRY-814); CRY-859 (computed V* flux shift)",
        "what_is_missing": "CRY-807 covers only bare products of link turns (no moving walk, since K_p does not commute with moving Utick); waits on (c) charge as a source of turns (CRY-859, replacing put-in CRY-814) and a gauge-covariant moving walk in Lean.",
    },
    "CRY-162": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-766 (PauliOnTheSixteen); CRY-772 (ExchangeSignOfTwoWalkers); CRY-785 (Physics/SpaceTime/PauliWithOneHand.pauli_with_one_hand)",
        "what_is_missing": "CRY-785 proves spin-singlet antisymmetry for two walkers under the put-in that both share the same value of the second factor; waits on (c) many identical walkers (why alike walkers agree in the second factor, spin triplets, N > 2 walkers, and spatial Fock exclusion).",
    },
    "CRY-163": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-785 (PauliWithOneHand, linked); CRY-772 (run 1760 spin-1/2 vs spin-1 check)",
        "what_is_missing": "Waits on (c) many identical walkers (deriving why identical walkers share the second factor and why integer vs half-integer spin forces exchange symmetry in 3+1D dynamics).",
    },
    "CRY-164": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-798 (Reached/TunnellingOnTheWalk.tunnelling_on_the_walk)",
        "what_is_missing": "CRY-798 proves evanescent exponential decay and glues two constant-nu solutions across a step by hand; missing a single place-dependent potential/field walk across a barrier and potential-step Klein tunnelling.",
    },
    "CRY-165": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) a bound state and charge as a source of turns (CRY-859, 1/r Coulomb potential in a two-body walk).",
    },
    "CRY-166": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) many identical walkers (Pauli exclusion / Fermi sea) and temperature and a crowd (CRY-858).",
    },
    "CRY-167": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "Physics/Thermo/CrowdTemperature.planck_occupation, planck_occupation_tsum (pure Mathlib geometric mean, zero tower objects, unregistered); CRY-858 (computed mean occupation)",
        "what_is_missing": "CrowdTemperature.lean proves only the pure-Mathlib geometric-distribution mean r/(1-r) = 1/(exp(nu/T) - 1) with no tower objects; waits on (c) temperature and a crowd (CRY-858 second read) plus the light band's density of modes (CRY-151) for the full nu^3/(exp(nu/T) - 1) blackbody spectrum.",
    },
    "CRY-170": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-098 (no signalling), CRY-100 (Bell's inequality), CRY-627 (KS 11-basis), CRY-735 (BellOnThePair), CRY-854/CRY-860 (computed)",
        "what_is_missing": "Component theorems exist, but CRY-860 shows the present Bell instance fails under the time i (J) and must be re-based on the light-band qubit (Queue E3), and what the model drops (CRY-777, QUA-120) waits on (c) what a reading is.",
    },
    "CRY-172": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (QUA-134 on old map; Physics/SpaceTime/PauliAndOscillator is target_lean)",
        "what_is_missing": "Waits on (c) a bound state (a discrete quadratic-potential walk on the tower's objects).",
    },
    "CRY-173": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-601 (Reached/TargetsAttachSecond.free_wave_keeps_momentum); CRY-742 (GalileoSlowLimitOnTheWalk); CRY-802 (Reached/GalileoOnTheRule.galileo_on_the_rule)",
        "what_is_missing": "CRY-802 covers a slow wave packet of one free walker with O(t) remainder; waits on (c) a bound state (a body made of two or more chi that keep meeting moving force-free) and a time-uniform packet bound.",
    },
    "CRY-175": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (2nd law as counting under (R) only)",
        "what_is_missing": "Waits on (c) counts that change in time and temperature and a crowd (CRY-858): dynamical entropy growth / mixing in time (explicitly listed as not reached in CRY-858).",
    },
    "CRY-176": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (computed P = 1/(15360 pi M^2) given (F) and Planck)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858), Planck's spectrum (CRY-167), and counts that change in time (dynamical back-reaction as M decreases).",
    },
    "CRY-177": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (computed from crowd definition); Physics/Thermo/CrowdTemperature.binom_ratio_eq_prod, binom_ratio_bounds, binom_ratio_bounds_shares, fermi_iff_log_ratio (pure Mathlib, zero tower objects, unregistered)",
        "what_is_missing": "CrowdTemperature.lean proves finite-bath binomial ratio bounds and Fermi identities in pure Mathlib only (zero tower imports/objects, unregistered in crystal.jsonl); waits on (c) temperature and a crowd (CRY-858 second read & adoption on tower objects), the B -> infty Tendsto limit, and general energy spectra beyond binary ticks.",
    },
    "CRY-178": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (notes not reached)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858) and counts that change in time / dynamical horizon microstate entropy.",
    },
    "CRY-179": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Waits on (c) counts that change in time and temperature and a crowd (CRY-858) for dynamical dark-hole evolution and radiation entropy.",
    },
    "CRY-180": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-739 (by-hand note that finite counts keep alpha > 0, N > 0 everywhere)",
        "what_is_missing": "Waits on (c) counts that change in time (dynamical infall at/inside rho = M/2 and finite-count proof in Lean).",
    },
    "CRY-181": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (CRY-777 Born put-in)",
        "what_is_missing": "Waits on (c) what a reading is (how a wave becomes one definite bit at a meeting/horizon).",
    },
    "CRY-182": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-858 (notes not reached)",
        "what_is_missing": "Waits on (c) temperature and a crowd (CRY-858) and counts that change in time / horizon energy-entropy bound.",
    },
    "CRY-183": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "None on clean crystal (CRY-799 notes <cos H> vs <H>)",
        "what_is_missing": "Waits on (c) what a reading is and a positive walk Hamiltonian H (orthogonalization time bound in terms of walk energy).",
    },
    "CRY-344": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-010 (whole for 3/8 at unification); CRY-457 (Physics/Particles/WeinbergAngle 1-loop betas & QCD pole invariant 23/134)",
        "what_is_missing": "Needs (d) RG running from 3/8 down to ~0.231 with threshold masses for E8's further content (SM desert alone gives 0.2076/0.2106; CRY-837).",
    },
    "CRY-345": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-457 (Physics/Particles/WeinbergAngle b_3 = -7); CRY-837, CRY-840 (computed)",
        "what_is_missing": "Needs (d) unified gauge coupling at the top, threshold masses of E8's further content, and RG running down to M_Z (CRY-837, CRY-840).",
    },
    "CRY-346": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-837 (computed census)",
        "what_is_missing": "Needs (c) a bound state (proton mass from confinement, CRY-155) and (d) overall electron mass scale (~10^{23} count; CRY-837).",
    },
    "CRY-347": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-664 (Physics/Masses/FamilyTriangle); CRY-731 (Physics/Masses/KoideFromEvents); CRY-708 (2/3, 1/3 shares); CRY-725, CRY-843 (computed)",
        "what_is_missing": "Lean proves Koide Q = 2/3 for three balanced events round a triangle; waits on (c) deriving why the family coupling is that sum, why delta = 2/9 is the phase (and lepton amounts on Higgs-shaped roots CRY-850/851), and (d) pole vs running mass scale.",
    },
    "CRY-348": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-837, CRY-846..851 (computed)",
        "what_is_missing": "Waits on (c) the amounts on the Higgs-shaped roots (breaking P = s_7 s_8 differently for up-type and down-type) and (d) RG running / overall Yukawa scales.",
    },
    "CRY-349": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-837 (computed: delta=2/9 gives 0.0035 vs 0.030)",
        "what_is_missing": "Waits on (c) the amounts on the Higgs-shaped roots and right-handed neutrino Majorana/seesaw mechanism + (d) scale.",
    },
    "CRY-350": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-837, CRY-839, CRY-846..851, CRY-860 (computed CKM lead 1 + c_0 F)",
        "what_is_missing": "Waits on (c) the amounts on the Higgs-shaped roots (deriving c_0 = (1 - e^{-i tau})/(tau sqrt12) or equivalent rule on the stack without fitting).",
    },
    "CRY-351": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-837, CRY-846, CRY-850, CRY-851 (computed)",
        "what_is_missing": "Waits on (c) the amounts on the Higgs-shaped roots plus whatever separates leptons from quarks (CRY-851).",
    },
    "CRY-352": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-436, CRY-439, CRY-457 (Physics/HiggsAndPhoton tree m_W/m_Z = sqrt(5/8), quartic ratios)",
        "what_is_missing": "Needs (c) dynamical EWSB / Higgs-shaped root vacuum past the V_YM >= 0 no-go and (d) RG running to M_Z (CRY-837).",
    },
    "CRY-353": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-457 (Physics/HiggsAndPhoton V_YM >= 0 no-go, Physics/Particles/WeinbergAngle CW barrier); CRY-837",
        "what_is_missing": "Needs (c) dynamical EWSB / Higgs-shaped root vacuum and (d) hierarchy scale v_EW / M_Pl and running of lambda_H.",
    },
    "CRY-354": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "CRY-582, CRY-597, CRY-604 (HL-35: G <= 24/(pi^2(3 G_0 - 1)) = 0.7648 lattice steps^2 under untested assumptions)",
        "what_is_missing": "Needs (d) the lattice spacing in metres / density-to-weight ratio T/W and the ~10^{23} mass-scale count (CRY-837), plus (c) a bound state for m_p.",
    },
    "CRY-355": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-436, CRY-461 (Physics/Particles/StrongCP, Z5Z6OrbifoldAndNelsonBarrCP)",
        "what_is_missing": "Waits on (c) dynamical PQ/orbifold symmetry breaking and a bound state (QCD instanton vacuum), plus (d) PQ scale.",
    },
    "CRY-356": {
        "proposed_standing": "open",
        "bucket": "d",
        "theorem_or_record": "None on clean crystal",
        "what_is_missing": "Needs (c) growth / cosmological vacuum energy on the stack and (d) Planck-to-cosmological scale fixing.",
    },
    "CRY-357": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-461 (Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP)",
        "what_is_missing": "Waits on (c) counts that change in time (out-of-equilibrium CP dynamics), temperature and a crowd (CRY-858), and (d) dark-sector mass/freeze-out scales.",
    },
    "CRY-358": {
        "proposed_standing": "in part",
        "bucket": "b",
        "theorem_or_record": "CRY-216, CRY-250, CRY-254, CRY-679, CRY-809 (Physics/Particles/ThreeFamiliesCount.three_families_and_a_fourth), CRY-838 (Physics/Particles/OneWalkerPerChi.one_walker_per_chi_is_chiral), CRY-853 (Physics/SpaceTime/FourCopiesAndFourLinks)",
        "what_is_missing": "The 3 + 1 split (three copies alike under all SM labels and a fourth apart, in one chiral set of 4 sixteens) is proven in Lean; missing: why the 4th copy is heavy / decoupled from Z-decay so N_gen = 3 light families (spine/three-and-a-fourth.md, spine/constants.md).",
    },
    "CRY-460": {
        "proposed_standing": "open",
        "bucket": "c",
        "theorem_or_record": "CRY-461 (Physics/Particles/KKProtonStabilitySpin8PeriodicityAndBianchi, target_lean on CRY-460)",
        "what_is_missing": "Waits on (c) a bound state (hadronic confinement), amounts on the Higgs-shaped roots / dynamical EWSB, and orbifold/vacuum selection.",
    },
}


# Reference boxes among F1's explicit candidates that are ALREADY 'whole' in crystal.jsonl
ALREADY_WHOLE_REFS = [
    {
        "id": "CRY-168",
        "name": "Lorentz violation on a net",
        "lean": "Physics/SpaceTime/LeadingLorentzViolationOnTheWalk.leading_lorentz_violation (CRY-748)",
        "note": "Already whole for the rule in time's quartic defect Delta_4 with O(eps^6) remainder; the companion box CRY-094 ('special relativity: the leading Lorentz defect and the full group') remains 'in part' (b) pending 3D rotations / full SO^+(1,3) and wave packets.",
    },
    {
        "id": "CRY-010",
        "name": "the weak mixing angle at full symmetry (3/8)",
        "lean": "Physics/E8/Hub.three_eighths, Physics/Particles/GaugeAnomaliesAndChirality.CopyUniversalBMinusLAndTreeRatio",
        "note": "Already whole for the tree-level unification value 3/8 (given coupling-as-length); the companion box CRY-344 ('the weak mixing angle (sin^2 theta_W)') remains 'open' (d) pending RG running and threshold masses down to ~0.231.",
    },
    {
        "id": "CRY-111",
        "name": "Tolman's law",
        "lean": "Mixed/Gravity/TolmanOnTheShares.tolman_on_the_shares (CRY-790)",
        "note": "Already whole given put-in CRY-813 (equilibrium = one weight of far frequency). CRY-858 (computed) derives Tolman's law from the crowd definition, which would retire put-in CRY-813 once formalised in Lean (CrowdTemperature.lean does not yet include Tolman from maximal ways).",
    },
]


F1_CANDIDATES = [
    ("Heisenberg (CRY-821)", "CRY-091"),
    ("Ehrenfest", "CRY-092"),
    ("Fermion doubling", "CRY-108"),
    ("Fresnel's drag", "CRY-072"),
    ("The leading Lorentz defect (CRY-168 / CRY-094)", "CRY-094"),
    ("The number of generations", "CRY-358"),
    ("The weak mixing angle at unification (CRY-010 / CRY-344)", "CRY-344"),
    ("Tolman (now from the definition, CRY-111 / CRY-858)", "CRY-111"),
    ("Coulomb", "CRY-105"),
    ("Reissner-Nordström", "CRY-104"),
    ("Aharonov-Bohm", "CRY-159"),
    ("Boltzmann's distribution", "CRY-177"),
]


def main():
    inv_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "named_inventory.json")
    inv = json.load(open(inv_path))
    non_whole = inv["non_whole"]
    nw_by_id = {e["id"]: e for e in non_whole}

    # Check exact 1-to-1 coverage
    missing = set(nw_by_id.keys()) - set(CLASSIFICATIONS.keys())
    extra = set(CLASSIFICATIONS.keys()) - set(nw_by_id.keys())
    assert not missing, f"Missing classifications for: {sorted(missing)}"
    assert not extra, f"Extra classifications not in non_whole: {sorted(extra)}"

    # Verify Lean module & theorem names cited in Attach/ or Storeys/ exist
    ln = registry.lean_names()
    all_recs = {r["id"]: r for r in registry.load("all")}
    for rid, c in CLASSIFICATIONS.items():
        assert c["bucket"] in ("a", "b", "c", "d"), f"Bad bucket on {rid}"
        assert c["proposed_standing"] in ("whole", "in part", "open"), f"Bad standing on {rid}"
        for ref in re.findall(r"\b(?:CRY|MAT|EIN|WAL|COS|BOT|STA|QUA)-\d{3}\b", c["theorem_or_record"]):
            assert ref in all_recs, f"Unknown record {ref} cited in {rid}"
        for m in re.finditer(r"((?:Attach|Storeys)/[A-Za-z0-9_/]+)\.([A-Za-z0-9_']+)", c["theorem_or_record"]):
            mod, thm = m.group(1), m.group(2)
            assert mod in ln, f"Unknown Lean module {mod} in {rid}"
            if thm == "lean":
                continue
            assert thm in ln[mod], f"Theorem {thm} not in {mod} ({rid})"

    # Build JSON patch output in exact crystal order
    json_out = []
    for e in non_whole:
        rid = e["id"]
        c = CLASSIFICATIONS[rid]
        json_out.append(
            {
                "id": rid,
                "name": e["name"],
                "current_status": e["status"],
                "proposed_standing": c["proposed_standing"],
                "bucket": c["bucket"],
                "theorem_or_record": c["theorem_or_record"],
                "what_is_missing": c["what_is_missing"],
            }
        )

    json_path = os.path.join(ROOT, "notes", "batch4", "BoxesTheSpineEarns.json")
    os.makedirs(os.path.dirname(json_path), exist_ok=True)
    with open(json_path, "w") as f:
        json.dump(json_out, f, indent=2, ensure_ascii=False)
        f.write("\n")

    # Counts
    bucket_counts = {b: sum(1 for x in json_out if x["bucket"] == b) for b in ("a", "b", "c", "d")}
    standing_counts = {s: sum(1 for x in json_out if x["proposed_standing"] == s) for s in ("whole", "in part", "open")}

    # Build Markdown report
    lines = []
    lines.append("# Boxes the Spine Earns (Part F1 Audit)")
    lines.append("")
    lines.append(
        "Audit of every non-whole named record in `registry/results/crystal.jsonl` against the spine "
        "(`registry/headlines.json`, `spine/*.md`), records `CRY-780` through `CRY-860`, and exact Lean theorem "
        "statements in `Physics/Storeys/` and `Physics/Attach/`. Generated with strict adherence to `the working rules`: "
        "*the Lean statement must really be the named law, not a neighbour of it*."
    )
    lines.append("")
    lines.append("## Summary")
    lines.append("")
    lines.append(f"- **Total named boxes in `crystal.jsonl`:** {inv['total_named']}")
    lines.append(f"- **Already whole (`fill_level == 3`):** {inv['whole_count']}")
    lines.append(f"- **Non-whole named boxes audited:** {inv['non_whole_count']}")
    lines.append(
        f"- **Bucket counts among the {inv['non_whole_count']} non-whole boxes:** "
        f"(a) whole = **{bucket_counts['a']}**, "
        f"(b) earned in part = **{bucket_counts['b']}**, "
        f"(c) waits on a definition = **{bucket_counts['c']}**, "
        f"(d) constant needing running/scale = **{bucket_counts['d']}**."
    )
    lines.append(
        f"- **Proposed standings:** `'whole'` = {standing_counts['whole']}, "
        f"`'in part'` = {standing_counts['in part']}, `'open'` = {standing_counts['open']}."
    )
    lines.append(
        "- **Uniform classification criterion:** `(a)` `'whole'` requires a `Storeys/` or `Attach/` Lean theorem "
        "stating the textbook law itself on tower objects (not a neighbour); `(b)` `'in part'` requires at least one "
        "earned partial **Lean** theorem on the tower's own objects (`Storeys/` or `Attach/`, excluding pure-Mathlib "
        "calculus/series helpers with zero tower objects, superseded claims, and `computed`-only `fill_level == 1` "
        "leads); `(c)` `'open'` covers boxes with no earned Lean part on tower objects waiting on one of the eight "
        "definitions (including `computed`-only `fill_level == 1` boxes `CRY-107`, `CRY-153`, `CRY-151` whose only "
        "`part_of` is superseded `CRY-622`, and `CRY-114`, `CRY-167`, `CRY-177` whose `CrowdTemperature.lean` helpers "
        "use only `Mathlib` without tower objects); `(d)` `'open'` covers constants needing running or scale."
    )
    lines.append(
        "- **Key takeaway:** Under the strict textbook-law rule, **none** of the 89 non-whole named boxes "
        "qualifies to flip to `'whole'` yet (`a = 0`). Three of F1's explicit candidate topics already have a "
        "companion box marked `'whole'` in `crystal.jsonl` (`CRY-168` leading Lorentz defect, `CRY-010` weak "
        "mixing angle $3/8$ at unification, and `CRY-111` Tolman's law under put-in `CRY-813`), while their "
        "broader or un-assumed counterparts (`CRY-094`, `CRY-344`, and removing `CRY-813` via `CRY-858`) remain "
        "open or in part. Six `fill_level == 0` boxes (`CRY-103`, `CRY-137`, `CRY-156`, `CRY-157`, `CRY-170`, "
        "`CRY-358`) and one `fill_level == 1` box (`CRY-108` via `CRY-765`) now have earned partial Lean theorems "
        "on tower objects not yet linked via `part_of`."
    )
    lines.append("")

    lines.append("## Reference: F1 candidates already whole on companion records")
    lines.append("")
    for ref in ALREADY_WHOLE_REFS:
        lines.append(f"- **`{ref['id']}` ({ref['name']})** — already `'whole'` via `{ref['lean']}`. {ref['note']}")
    lines.append("")

    lines.append("## Explicit F1 Candidates (Detailed Verdict)")
    lines.append("")
    whole_by_id = {w["id"]: w for w in inv["whole_ids"]}
    for label, rid in F1_CANDIDATES:
        if rid in CLASSIFICATIONS:
            e = nw_by_id[rid]
            c = CLASSIFICATIONS[rid]
            lines.append(
                f"### {label} — `{rid}` (`{e['name']}`)"
            )
            lines.append(
                f"- **Current status / fill:** `{e['status']}` (fill level {e['fill_level']}) -> "
                f"**Bucket ({c['bucket']})**, proposed standing: **`{c['proposed_standing']}`**"
            )
            lines.append(f"- **Theorem or record:** {c['theorem_or_record']}")
            lines.append(f"- **What is missing:** {c['what_is_missing']}")
            lines.append("")
        else:
            w = whole_by_id[rid]
            lines.append(f"### {label} — `{rid}` (`{w['name']}`)")
            lines.append(f"- **Current status / fill:** `proven` (fill level 3, already **`whole`**)")
            lines.append(f"- **Lean:** `{', '.join(w['lean'])}`")
            if rid == "CRY-111":
                lines.append(
                    "- **Note on 'now from the definition':** `CRY-111` is already whole on put-in `CRY-813` "
                    "(equilibrium = one weight of the far frequency). `CRY-858` (computed, run 1792) derives "
                    "Tolman's law `Theta N = Theta_inf` from the crowd definition ('most ways at fixed total H'), "
                    "which would retire put-in `CRY-813` once formalised in Lean (`CrowdTemperature.lean` does not "
                    "yet include Tolman from maximal ways)."
                )
            lines.append("")

    lines.append("## Full Table of All 89 Non-Whole Named Boxes")
    lines.append("")
    lines.append("| ID | Name | Current | Proposed | Bucket | Theorem / Record | What is missing |")
    lines.append("|---|---|---|---|---|---|---|")
    for row in json_out:
        # Escape pipes for markdown table
        name_s = row["name"].replace("|", "\\|")
        tr_s = row["theorem_or_record"].replace("|", "\\|")
        miss_s = row["what_is_missing"].replace("|", "\\|")
        lines.append(
            f"| `{row['id']}` | {name_s} | `{row['current_status']}` | `{row['proposed_standing']}` | "
            f"({row['bucket']}) | {tr_s} | {miss_s} |"
        )
    lines.append("")

    lines.append("## Notes by F1 Bucket")
    lines.append("")
    lines.append("### Bucket (a): Earned as `'whole'` (0 newly promoted; 3 already-whole references)")
    lines.append(
        "No currently non-whole box satisfies the strict textbook-law criterion (`Storeys/` or `Attach/` Lean "
        "theorem stating the named law itself rather than a neighbour or partial case). As noted above, "
        "`CRY-168` (leading Lorentz defect on the rule in time), `CRY-010` ($\\sin^2\\theta_W = 3/8$ at full "
        "symmetry), and `CRY-111` (Tolman's law under put-in `CRY-813`) are already marked `'whole'` in `crystal.jsonl`."
    )
    lines.append("")
    lines.append(f"### Bucket (b): Earned in part ({bucket_counts['b']} boxes)")
    lines.append(
        "Under the uniform Lean-on-tower-objects criterion, this comprises all 19 `fill_level == 2` boxes, "
        "1 `fill_level == 1` box with an `Attach/` Lean theorem on `CombinedTick.Vs` (`CRY-108` via `CRY-765` "
        "`WeylPointsInPairsOnTheTick`), and 6 `fill_level == 0` boxes with earned Lean theorems on tower objects "
        "not yet linked via `part_of` (`CRY-103` via `CRY-828`; `CRY-137` via `CRY-803`; `CRY-156` via "
        "`CRY-827`/`CRY-853`/`CRY-457`; `CRY-157` and `CRY-358` via `CRY-809`/`CRY-838`/`CRY-853`; `CRY-170` "
        "via `CRY-098`/`CRY-100`/`CRY-627`/`CRY-735`). Note on neighbours: `CRY-762` (`part_of: CRY-072`) proves "
        "the boosted-speed `1 - 1/tau^2` law on the tower's `TR.C(U)` and `KW.velocity_addition_worldline` (so "
        "`CRY-072` stays `'in part'`), whereas `CRY-794` (`see: CRY-147`) proves only amplitude-scatter cones "
        "without touching gravity's field `N`/`psi` or counts `T` (so `CRY-147` stays `'open'`); likewise "
        "`CRY-739`/`CRY-791` earn $\\kappa = 1/(4M)$ under `CRY-082` (`part_of: CRY-082`), while `CRY-112` has no "
        "horizon area/first-law differential theorem in Lean and stays `'open'`. Many `(b)` boxes also wait on a "
        "definition from `(c)` or a scale from `(d)` to become whole."
    )
    lines.append("")
    lines.append(f"### Bucket (c): Waits on a definition ({bucket_counts['c']} boxes)")
    lines.append(
        "Includes `computed`-only `fill_level == 1` boxes (`CRY-107`, `CRY-153`), `CRY-151` (whose only `part_of` "
        "`CRY-622` is superseded and `CRY-804` sits in the wrong `Rev=-1` sector), and `CRY-114`/`CRY-167`/`CRY-177` "
        "(whose `CrowdTemperature.lean` helpers use only `Mathlib` with zero tower objects and wait on `CRY-858`). "
        "Grouped by the eight missing definitions listed in F1 (some boxes wait on more than one): "
        "(1) **temperature and a crowd (`CRY-858`)**: `CRY-066`, `CRY-110`, `CRY-112`, `CRY-113`, `CRY-114`, "
        "`CRY-116`, `CRY-132`, `CRY-133`, `CRY-142`, `CRY-166`, `CRY-167`, `CRY-175`, `CRY-176`, `CRY-177`, "
        "`CRY-178`, `CRY-179`, `CRY-182`; "
        "(2) **charge as a source of turns (`CRY-859`)**: `CRY-104`, `CRY-107`, `CRY-151`, `CRY-153`, `CRY-165` "
        "(plus partial boxes `CRY-095`, `CRY-105`, `CRY-106`, `CRY-150`, `CRY-159`); "
        "(3) **bound state**: `CRY-140`, `CRY-155`, `CRY-158`, `CRY-165`, `CRY-172`, `CRY-460` (plus `CRY-173`, `CRY-346`); "
        "(4) **many identical walkers**: `CRY-140`, `CRY-153`, `CRY-158`, `CRY-163`, `CRY-166` (plus `CRY-162`); "
        "(5) **counts that change in time**: `CRY-071`, `CRY-073`, `CRY-074`, `CRY-077`, `CRY-079`, `CRY-081`, "
        "`CRY-099`, `CRY-131`, `CRY-134`, `CRY-136`, `CRY-138`, `CRY-139`, `CRY-141`, `CRY-142`, `CRY-143`, "
        "`CRY-146`, `CRY-147`, `CRY-148`, `CRY-153`, `CRY-175`, `CRY-176`, `CRY-178`, `CRY-179`, `CRY-180`, "
        "`CRY-182`, `CRY-357`; "
        "(6) **what a reading is**: `CRY-181`, `CRY-183` (plus `CRY-096`, `CRY-170`); "
        "(7) **amounts on the Higgs-shaped roots**: `CRY-135`, `CRY-348`, `CRY-349`, `CRY-350`, `CRY-351`, `CRY-355` "
        "(plus `CRY-154`, `CRY-156`, `CRY-157`, `CRY-347`, `CRY-352`, `CRY-353`); "
        "(8) **growth**: `CRY-079`, `CRY-081`, `CRY-131`, `CRY-132`, `CRY-133`, `CRY-134`, `CRY-135`, `CRY-136`, "
        "`CRY-139`, `CRY-141`, `CRY-142` (plus `CRY-137`, `CRY-356`)."
    )
    lines.append("")
    lines.append(f"### Bucket (d): Constants needing a running or a scale ({bucket_counts['d']} boxes)")
    lines.append(
        "`CRY-152` ($\\alpha_{\\mathrm{EM}}$), `CRY-344` (low-energy $\\sin^2\\theta_W$; unification $3/8$ is whole in `CRY-010`), "
        "`CRY-345` ($\\alpha_s$), `CRY-346` ($m_e/m_p$, also needs bound state), `CRY-352` ($m_W/m_Z, m_H/m_Z$, "
        "tree ratios in `Physics/HiggsAndPhoton`), `CRY-353` ($v_{\\mathrm{EW}}/M_{\\mathrm{Pl}}, \\lambda_H$), "
        "`CRY-354` ($\\alpha_G$, lattice bound in `HL-35`), `CRY-356` ($\\Lambda \\ell_{\\mathrm{Pl}}^2$, also needs growth). "
        "See `spine/constants.md` and `CRY-837` for the five named missing pieces."
    )
    lines.append("")

    md_path = os.path.join(ROOT, "notes", "batch4", "BoxesTheSpineEarns.md")
    with open(md_path, "w") as f:
        f.write("\n".join(lines))

    print(f"Wrote {json_path} ({len(json_out)} entries) and {md_path}.")
    print("Buckets:", bucket_counts, "| Standings:", standing_counts)


if __name__ == "__main__":
    main()
