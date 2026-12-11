# Run 226c — the real-time face of the counting model: waves, and the 2PN ruler

Lab notebook, 2026-11-08, about 17:12–18:05. Repo ``, folder `run226/` (226a and 226b are in `NOTEBOOK.md`).
Lean: `Physics/Stage11.lean`.

Abbreviations, defined once:
- PN = post-Newtonian order (1PN: g₀₀ to U², g_ij to U; 2PN: g_ij to U²);
- TLM = transmission-line matrix, the classical name of the scattering rule used here. It is the same as a Grover-coin walk on links;
- P = the walkers' hop operator, (1/6)·Σ over the 6 neighbours;
- χ_ij = the tensor count (a symmetric 3×3 field per cell);
- σ_ij = matter stress (here a strut between two bodies);
- F = M₁M₂/d², the Newtonian force between two bodies.

## Step 1 — link waves with the matter sink (GATE)

### Construction
Each node has 6 incoming link amplitudes. One tick: V = (1/3)Σ in; out_d = V − in_{−d} (Grover / TLM, lossless and orthogonal);
each amplitude moves one link. Reservoir nodes (|x| > R) are clamped at V = λ.
Two sink versions were tried in matter:
- v1, **lossy coin**: out_d = αV − in_{−d}, with α = 1 − k;
- v2, **damped node**: out_d = α(V − in_{−d}), with α = 0.408 chosen so that the interior static equation has k = (1 − α)²/(1 + α²) = 0.3.

The amplitude the ticks lose is injected into the heat links, so ticks + heat is a free wave with reservoir 2λ.
Read-outs: ticks, heat, U = (heat − ticks)/λ, clock, and node counts driven by the pair rates with the wave amplitudes.
Code: `c_links.py` (v1 kept as `c_links_v1_lossycoin.py`).

### Probe (R = 12, a = 4, k = 0.3; 2.3–2.4 ms/tick, 4000 ticks, average over the last 2000)
| r | U wave (v1) | U wave (v2) | U walkers (exact mean) | ruler (nodes) wave | H² walkers |
|---|---|---|---|---|---|
| 5 | 0.00000 | 0.00000 | 1.0229 | 1.00000 | 2.2873 |
| 8 | 0.00000 | 0.00000 | 0.3834 | 1.00000 | 1.4205 |
| 12 | 0.00000 | 0.00000 | 0.0365 | 1.00000 | 1.0368 |

- Total (ticks + heat) is uniform to 9·10⁻¹⁶. Link rms settles at 1.18 (v1) or 1.024 (v2) and does not ramp. Residual oscillation of the tick field is 1–6·10⁻³.
- **The settled exterior is flat: U ≡ 0 to 10⁻⁵, clock 1, ruler 1, at every radius, for both sinks.** The gate fails.

### Why (`Stage11.lean`, new to us; the transmission-line facts are textbook)
- `static_link_flat`: if the two amplitudes on a link between free nodes are static, then a = V_x − b and b = V_y − a, so V_x = V_y.
  On the connected free exterior a static state has one value, the reservoir's λ (`static_flat_path`).
- `static_current_free`: a static link still carries any net current c (amplitudes v/2 ± c) at equal node values.
  **The sink is fed ballistically: current flows without a potential drop.** The walkers' 1/r deficit is a *resistance* effect
  (Fick: current ∝ −∇ρ), and coherent transport has no resistance.
- Bug-like detour (my error): on paper I first derived the v1 static equation as W = αPW (a sink). Redoing it gives **W = PW**, so α cancels.
  The node recurrence V(t+1) = 2P(αV) − (2α − 1)V(t−1) has no static sink term. For v2 the interior recurrence does have one,
  but the link-level lemma above wins: the exterior is flat anyway.
- `wave_time_average`: for δ(t+1) + δ(t−1) = 2Qδ(t), 2(I − Q)Σδ = δ(1) − δ(0) + δ(T) − δ(T+1).
  So a reversible wave reproduces the walkers' field (I − Q)V = s **only if s is put in as a node source** (a charge).
  At the link level a source needs injected amplitude that grows linearly in time (the accumulated conversions), not a sink.

### What the settled state is (Step 1b, `c_ballistic.py`: complex amplitudes, random-phase reservoir, absorbing boundary; R = 16, a = 3, 6000 ticks, 2.1 min per run)
- With no sink, the interior intensity is flat: 1.002 ± 0.001.
- With the damped-node sink (α = 0.408, absorbing 18.0 per tick), the intensity deficit vs the no-sink run is
  0.159, 0.100, 0.073, 0.055, 0.047, 0.037, 0.031, 0.027, 0.021 at r = 5…13.
- **Log-slope −2.01 (r = 7…13), −2.10 (5…13): a ballistic 1/r² shadow, not the walkers' 1/r.** Ballistic flux balance gives the same:
  F = 4πr²·(deficit)·v, so the deficit is ∝ 1/r². (Fits with the wall term: 1/r² rel. resid 9 %, 1/r 12 %. The log-slope decides.)
- Labels: "ballistic transport gives a 1/r² shadow" is textbook; its reading here is ours.

**GATE 1: FAILED.** Link waves fed by the same sink do not reproduce T(U), H(U), the clock or the ruler.
The settled real-amplitude state is flat outside the matter. The settled incoherent intensity has a 1/r² shadow.
Per the brief, Step 2 (radiation) was not run.

### Failed attempts and bugs (Step 1)
1. v1 lossy coin: the sink vanishes at zero frequency (α cancels). This was my algebra error on paper (W = αPW claimed, W = PW true).
2. v2 damped node: the interior static equation is a sink, but the exterior is still flat (link lemma).
3. First intensity probe: I assumed the far intensity was 3 (6 links × 1/2). The walk settles at 1.0 instead, because random phases each tick
   make the drive broadband. Fixed by using a no-sink control run as the reference.
4. The probe at 300 ticks had not filled the box (mean intensity 1.09 at t = 200). Rerun at 6000 ticks, which settles by t ≈ 1000.

## Step 3 — the 2PN ruler (theory, sympy; done before the gate because it needs no link dynamics)

`c_theory3.py` (77 s) and `c_theory3b.py` (35 s). Metric: N = T/H(U), γ_ij = H⁴δ_ij + K_ij, with U = M₁/r₁ + M₂/r₂.

1. Linearised Ricci gives δR[K] = −S/2 with S_ij = U∂ᵢ∂ⱼU − 3∂ᵢU∂ⱼU + δᵢⱼ|∇U|², which needs **K = (U²/2)δ − 4χ** with ∇²χ_ij = ∂ᵢU∂ⱼU.
   Paper: δR[U²δ] = −(∂U∂U + U∂∂U + δ|∇U|²) and δR[χ] = −½∂U∂U, provided ∂_kχ_kj = ∂_j(U²/4).
2. With χ from Fock's function (∇² ln(r₁ + r₂ + r₁₂) = 1/(r₁r₂), checked to 10⁻¹⁷), only the cross terms are needed.
   The transverse components close to 10⁻¹⁸, but **the components along the body axis do not** (residual up to 2.4).
   The reason: ∂_k(∂_kU∂_jU) = ∇²U·∂_jU is a point force at each body. In the counts nothing holds the bodies apart, so the stress isn't conserved there.
3. **Adding a strut (line stress between the bodies) closes it exactly**: K += c_s(n n)L + c_d δ L, with L the line potential.
   The fit gives c_s = +0.444444 and c_d = −0.444444, which are **+4F and −4F** (F = M₁M₂/d² = 1/9). Residual 1.3·10⁻¹⁶, against 7.4·10⁻² without the strut.
   That means ∇²χ_ij = ∂ᵢU∂ⱼU + 4π(σ_ij − δ_ij σ_kk), with σ = F n n on the segment.
4. **Comparison with GR (textbook 2PN, harmonic gauge):** g_ij = δ(1 + 2V + 2V²) + 4Ŵ_ij, ∇²Ŵ_ij = −4π(σ_ij − δσ) − ∂ᵢV∂ⱼV.
   The counts metric's cross terms are H⁴ → 3U₁U₂, plus U₁U₂ from K, giving 4U₁U₂ = the cross term of 2V². And −4χ = 4Ŵ.
   **So per-axis rulers from a tensor count equal GR's static two-body 2PN spatial metric exactly (cross part), strut included.**
   The self terms differ only by gauge (isotropic vs harmonic radius).
5. Isotropic-only fix (K = c·U₁U₂·δ): the best c leaves residual rms 0.22 against S rms 0.76. No isotropic ruler closes 2PN.

Labels: the 2PN metric is textbook. That the counts need exactly ∇²χ = (field stress) + 4π(support stress − trace), and that the field stress is
∂ᵢU∂ⱼU ∝ jᵢjⱼ (products of the walkers' Fick currents, j = (λ/12)∇U), is new to us.

**Relation to Step 2 (paper only, since Step 2 did not run).** The tensor count needed at 2PN is sourced by the total **conserved** stress:
the field stress ∂ᵢU∂ⱼU plus the support stress. In linearised GR the same field h̄_ij, sourced by matter stress T_ij, is what radiates,
and conservation is what removes everything but + and ×. So it is plausible that one tensor count serves both. That is untested here.

## Lean (Stage 11, `Physics/Stage11.lean`, about 4.5 min to compile under load; standard axioms only)
| theorem | label |
|---|---|
| `static_link_flat`, `static_flat_path` (static links ⇒ flat node field on free nodes) | new to us (textbook TLM fact) |
| `static_current_free` (current without potential drop) | new to us |
| `wave_time_average` (2(I − Q)Σδ = boundary terms) | new to us (elementary) |

The 2PN results are sympy only.

## Not done
- Step 2 (waves, polarisation, controls): blocked by the gate. A design is ready: node-sourced wave equations for h̄_μν with a conserved
  oscillating quadrupole, and the gauge-invariant R₀ᵢ₀ⱼ split into scalar, vector and tensor parts.
  It would test a sourced field theory, though, not the link waves fed by the sink.
- A link-wave model with the right static limit would need the source as accumulated conversions (a charge), or a dissipative channel.
  Both change the hypothesis.

Build: the full `lake build` passed at 18:05; 56 theorems in `axioms.txt`, all on the standard three axioms. The build was slow because the machine was at load 27–89 from other sessions.
Note: another session added `Physics/Momentum249.lean` and `run249/` to this repo while 226c ran. I did not touch them.
