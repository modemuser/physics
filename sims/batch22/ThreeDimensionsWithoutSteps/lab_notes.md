# Lab Notes — Q3: ThreeDimensionsWithoutSteps

- **Searched first:** `registry.py find "places per link" "omega"`, `seen.py "places per link" "omega"` (`run 1672` T3 Kronecker vs random dither on 2D net).
- **Tested:** Eliminating Batch 21 W2's 3D integer-shell Fresnel reflection (`dy_inward = -2.878`) on the Strang-split unitary walk using 3D spatial Kronecker dithering (`halton_3d_dither`) and crowd-sampled dithering (`crowd_dither`) vs naive integer shell rounding (`shell_rounded`).
  1. Full 3D Strang walk (`96 x 76 x 28`, `< 120 MB` RAM) at `b = 12, 18, 24`.
  2. Equatorial 2D Strang slice (`k_z = 0`, `220 x 180`) across `b = 12, 18, 24, 36, 48, 60`, checking deflection vs `4M/b` (finite-path Einstein integral), backward reflection `p_back`, and Shapiro delay.
- **Predictions:**
  - `shell_rounded` will show spurious reflection/deflection jumps off integer spherical shells (`p_back` large or erratic `dy_inward`).
  - `dithered` will eliminate coherent shell reflection (`p_back` near zero), match finite-path `4M/b` deflection smoothly from `b = 12` to `b = 60`, and match the GR Shapiro coordinate delay.
  - `crowd_dither` (random spatial dither) will eliminate coherent shells too, with slightly higher incoherent scatter than Kronecker dithering (matching `run 1672` T3).
