# Lab Notes — D3 `Simultaneity`

- **Searched first:** `registry.py find "simultaneity" "evanescent"`, `seen.py "evanescent" "walker"`.
- **Tested:** Radar Einstein synchronization `(t_emit + t_recv)/2 = 0` for a moving observer (`v = 0.50`) vs global chart ticks (`t = 0`), plus Strang high-`k` chromatic tilt and massive Dirac lattice momentum-addition boost defect.
- **Predicted BEFORE running:**
  - Chart ticks give one global slice `t = 0`, whereas internal radar gives `t_e = v x_e` as `k -> 0` (exact to integer rounding), acquiring an `O(k^2)` tilt at finite `k` (`v / c_sig(k)^2`) and non-additive `v_g(k_1 + k_2) != (u_1 + u_2)/(1 + u_1 u_2)` at `O(k^2)`.
