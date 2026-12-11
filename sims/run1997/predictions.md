# Run 1997: predictions (written before any computation; 7 Dec wave)

Question (our hunch): the modems at the different levels work like mirrors; different particles are reflected back
into E12 through different mirrors, which gives them different masses. Make exact: which mirror belongs to which root;
does a mirror see only its own roots; what comes back into E12; (guide) sizes.

Searched first: registry.py find and seen.py with 'slab generation', 'storey of a root', 'mirror return', 'first appears',
'Coxeter plane projection', 'cyclotomic part'. On file: CRY-1753 (the rule n = k mod h), CRY-284, 291, 299, 318, 328 (the
five pockets ker Phi_h(T_N), zero node k + 1, split E_k + A_(h-1), squared projections of the 64 matter roots and of the
240 roots by copy: 2+2, 3+1, 2+1+1, 3+1, 2+1+1), CRY-295, CRY-330 (growth), CRY-552, CRY-1734, 1752, 1754 to 1756.
NOT on file (0 records): the storey at which a root first appears against kind and generation; the pocket as a copy of
E_k's own turn (intertwining, orientation, factor); what the pocket returns on E12's four links.

Objects. Storey of a root = the largest node in its support (nodes as in src/python/physics/e8: E_k = first k nodes). Mirror of storey
k = the Phi_h part of the Coxeter element of E_(k+h), h the Coxeter number of E_k (k = 4..8: E9, E13, E18, E25, E38);
k = 3: the Phi_2 Phi_3 part of E9.

## 1. Which mirror belongs to which root
P1a. Slabs 2, 2, 4, 12, 20, 32, 54, 114 (MAT-046). Fairly sure.
P1b. Older labels: copy = (c6, c7, c8) = (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1) up to sign, so copy 1 is the whole slab of
     storey 6 (32 = 16 + 16), copy 2 lies in storey 7 (with 22 others), copies 3 and 4 both in storey 8. So the storey tells
     generations 1, 2 and {3, 4} apart and does NOT tell kinds apart (all sixteen states of a copy at one storey; lepton
     = down; left = right). Gauge roots of the D5 (40) at storeys 1 to 5. Fairly sure (by hand).
P1c. Tick's labels: I do not know. Guess: storey is not a function of kind or of place; every kind spread over several
     storeys.
P1d. Dependence on numbering: the storey is a property of the chain; the labels can be moved by C4 (which cycles the
     copies), so 'generation -> storey' depends on which generation is called first. Expect: yes, depends.

## 2. Does the mirror see only its own roots
P2a. The pocket vanishes on node k + 1 and is p = (u, 0, w), u on E_k, w on the chain A_(h-1); restriction to the first k
     nodes maps the pocket one-to-one onto ker Phi_h(c_k) and intertwines c_N with c_k, the SAME turn (not the inverse),
     for the bipartite order and for the standard order. Fairly sure for bipartite; less for the standard order.
P2b. Factor: the form of E_N on the pocket is NOT a single multiple of E_k's form in general; per Coxeter plane (exponent m)
     kappa_m = 1 + h u_k(m)^2 / (2 sin^2(pi m / h)), u_k(m) the end-node entry of the unit eigenvector of E_k's adjacency
     matrix (by hand, bipartite). For E9 (A4 against A4) kappa = 2 on both planes: an exact mirror image, factor 2.
     For the others the factor differs by plane. The by-hand formula may be off by the bipartite twist: not sure.
P2c. E9's Phi_2 Phi_3 part is E3 = A2 x A1 mirrored in the arm A5 (nodes 5..9; zero node 4), exact: E3's turn has order
     6 and 3 + 6 = 9; the vector for Phi_2 lives on nodes 2, 5, 7, 9 and the plane for Phi_3 on nodes 1, 3, 5..9.
     Likewise the whole Coxeter polynomial of E_k (not only Phi_h) returns at E_(k+h): E13 Phi_2 Phi_8 = D5, E18 Phi_3
     Phi_12 = E6, E25 Phi_2 Phi_18 = E7. Fairly sure.
P2d. The mirror does NOT see only its own roots: roots of lower storeys are roots of E_k and project with the same law;
     roots of higher storeys project too (through node k + 1 and the chain). Few zeros (CRY-299: 20, 6, 4, ... of 240).
     For a root r of E_k: |proj|^2 = sum over planes |r_m|^2 / kappa_m. Whether the projection is constant on the roots of
     storey k: guess no (several values).
     E38 sees all 240 roots (its pocket restricted to E8 is all of E8); |proj|^2 not constant unless kappa is one number
     (CRY-299 says copy 4 is lowest there, so not constant).

## 3. Back into E12
P3a. Orthogonal projection of the mirror part on E12 (the chain of nested projections is the same as the direct one).
     The part on the four links is linear in the root: f_i = <r, a_i>; own time T = <r, sum a_i>. I expect the own time
     of what comes back to carry generation forms (c6, c7, c8) for the mirrors with k < 8, because the pocket is cut at
     node k + 1, and for E38 I do not know. Guess: E9's mirror returns only a null vector (a multiple of n_1 = -delta) or
     nothing on the links.
P3b. Sizes: all order one (rational numbers with denominators from det of the pockets: 5, 14, 26, 73, ...). I do NOT
     expect widely different numbers from step 3 alone: any hierarchy has to come from the distances (step 4).
P3c. Lepton against down: same joining root, so no difference there (CRY-1755); on the legs differences by charges.

## 4. Guide
P4. lambda ~ 1.26 to 1.32 a turn; distances 1, 6, 13, 26: lambda^d ~ 1.3, 5, 35, 1400; squared (there and back) 1.6, 23,
    1200, 2 x 10^6. Measured spreads: tau/e ~ 3500, t/u ~ 8 x 10^4, b/d ~ 900. So 'of the size' in logarithm, I expect; no
    exact match and no assignment forced. A guide only.
