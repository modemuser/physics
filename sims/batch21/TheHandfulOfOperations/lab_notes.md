# W4 `TheHandfulOfOperations`: Lab Notes

**New relative to:** `the working rules` (25 Nov primitives: 4 links a place; tick = events of two, sum and difference, turns on single wires; event^2 = I), `DiracWalk.lean`, `CRY-1186` (bracket mass), `CRY-1203` (`X_16`).
**Spine section:** `The tick` / `Matter moves` (`step primitives`).

## Predictions (Written Before Running)
1. **Operations on 1 `χ` (`ℂ^2`, trace-1 state `ρ`) and on a pair (`ℂ^2 ⊗ ℂ^2 = ℂ^4`, 4 wires/links):**
   - On 1 `χ` (`ρ` Hermitian, `Tr ρ = 1`): conjugation by $U \in U(2)$, with projective group $PSU(2) = SO(3) = SU(2)/\{\pm 1\}$ preserving `Tr ρ = 1` and eigenvalues; any single-wire phase turn $Z(\theta) = \operatorname{diag}(e^{-i\theta/2}, e^{i\theta/2})$ and bit/Hadamard event $H_2 = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}$ ($H_2^2 = I_2$).
   - On a pair (`ℂ^4`): single-wire turns $SU(2) \times SU(2)$, exchange $P_{\text{swap}} |a,b\rangle = |b,a\rangle$ ($P_{\text{swap}}^2 = I_4$, trace-1 preserved, equals $E_{12} Z_2(\pi) E_{12}$ up to global phase on $\{01,10\}$), pairwise sum/difference event $H_{ij}$ ($H_{ij}^2 = I$, mapping $|i\rangle,|j\rangle \mapsto \frac{|i\rangle \pm |j\rangle}{\sqrt{2}}$), and tensor events $H_2 \otimes I, I \otimes H_2, H_2 \otimes H_2$.
2. **Exact word decompositions (`max_matrix_err < 1e-14`):**
   - **Grover coin `S_8` = `(1/4) 1 1^T - I_8` (`8 × 8`):**
     Decomposes cleanly into **3 layers of 2-wire sum-difference events** ($H_2^{\otimes 3}$, which as explicit pairwise 2-wire $H_{ij}$ events is `4 + 2 + 1 = 7` events), followed by a single-wire sign flip (`diag(+1, -1, ..., -1) = -I_8 * Z_{wire 0}` where `Z_{wire 0}` flips only wire 0's sign!), followed by uncomputing the 7 sum-difference events (`7 + 1 + 7 = 15` pairwise ops, or **depth 7** in parallel `{H_2, Z_0}` layers)! Wait: can `-I_8 * Z_{wire 0}` be realized literally with NO multi-qubit CCZ? On 8 *wires* (8 basis amplitudes `|0>..|7>`), wire `|0>` IS a single wire! Only when encoded in 3 *qubits* does projecting onto `|000>` need multi-qubit control; on an 8-wire link space, flipping wire `0` is a single-wire `π` phase turn (`T_0(\pi)`), and `-I_8` is global phase `e^{iπ}`! Both views (8-wire depth/pairwise count AND 3-qubit CCZ cost) will be verified explicitly.
   - **Hop rotations (`qx(p0) qy(p1) qz(p2)` in `DiracWalk.lean`):**
     Each factor is an axis-diagonal momentum turn `Z_a(p_a) = diag(e^{-i p_a}, e^{i p_a})` conjugated into the `{X, Y, Z}` basis via `H_2` (2 ops for `X`) and `S H_2` (4 ops for `Y`), giving total length `9` (or `5` if adjacent `H_2` / `S` turns compose!).
   - **Mass swap `X_16` & mass flip `C(μ) = cos μ I_{16} - i sin μ X_{16}`:**
     On each of 8 links, `(L_a, R_a)` mix by `X = H_2 Z(\pi) H_2` (or `C(\mu) = H_2 Z(-2\mu) H_2`), length `3` per link pair (depth `3`).
   - **E8 bracket mass (`exp(-i λ H_yuk ⊗ X_16)` on 2-hand 248-dim or 2-copy 2×2 block):**
     Unlike `X_16` (diagonal in root labels `a`), the bracket mass acts *off-diagonally* across root pairs `(a, b)` connected by a Higgs root `h = b - a` (`(L_a, R_b)` coupling of strength `λ T(a,b,h)`): on each Yukawa eigenpair (singular value `s`), it is a 2-wire `sum-diff + turn(2 λ s) + sum-diff` across DIFFERENT roots `(a, b)`, plus a `1`-wire phase turn (`T^30` phases if complex)!
   - **Lag / FIFO delay line of depth `D`:**
     A cyclic shift of length `D` on `D` tick-slot wires decomposes into `D - 1` sequential 2-wire exchanges `P_{0,1} P_{1,2} ... P_{D-2,D-1}` (length `D - 1` exchanges, or `3(D-1)` in `{H_2, Z_wire}` + phases).

## Actual Outcomes (Plain Report)
All predicted word decompositions held to floating-point machine epsilon (`≤ 1.28e-15`):
- **Single-χ / pair invariants:** `1 χ SU(2) Tr(rho)=1` error `2.24e-16`; `H_2^2 = I_2` error `3.16e-16`; `SWAP = H_12 T_2(pi) H_12` error `3.39e-16`; `Bell H_2 x H_2` involution error `8.88e-16`; `2-wire event H_12` involution error `3.16e-16`.
- **Grover coin `S_8`:** `15` pairwise ops (`7` tree sum-diff + `1` wire-0 π flip + `7` uncompute, `depth 7`, error `1.01e-15`), equally `H^{\otimes 3} (-T_0(\pi)) H^{\otimes 3}`.
- **Hop Weyl move `qx qy qz`:** `9` ops (`depth 9`, error `5.41e-16`).
- **Mass swap `X_16` & flip `exp(-i m X_16)`:** `24` ops (`depth 3`, error `9.58e-16`) / `32` ops (`depth 3`, error `9.22e-16`) across the `8` `(L_a, R_a)` link pairs.
- **E8 bracket mass block (2×2 inter-root pair):** `5` ops (`depth 5`, error `2.32e-16`).
- **FIFO lag cycle (`D=4, 6`):** `9` ops (`8.14e-16`) and `15` ops (`1.28e-15`). (An initial run hit `2.83`/`3.46` due to backward matrix multiplication order of adjacent transpositions; left-multiplying `sw_k @ W` fixed the shift direction immediately.)
