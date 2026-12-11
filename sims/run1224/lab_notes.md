# Run 1224: a light body falling in the field a heavy body lays down on the net

**Searched first.** Run 1210 and run 1223 (slope of the clock put in). Not done: the field laid down on the net by a heavy body.

**Tested.** Heavy body = a fixed source at one place; its field at rest by the plain rule on that net; clock (1 − u)/(1 + u). Light body: `MassOnNet.turned`, does not write. Lattice and liquid net.

**Predicted before.** Falls towards the heavy body at the law's speed to about 10%.

**Results.**
- Lattice: speed over law 0.86, 0.97, 0.98, 0.97, 0.96, 0.92 (stretches of ten ticks), no drift off the line. Held.
- Liquid: 0.74, 0.89, 0.78, 0.68, 0.55 (stretches of twenty). It falls, but lags, and the lag grows. With a wider packet on a larger net (`wider.py`): 0.69, 0.79, 0.74, 0.62, 0.52. FAILED on the liquid net; the width is not the cause (that was my second prediction; it failed too).

**Three slips of mine.** (1) First go: a field ten times too strong; the body fell through the heavy one (`log_first_go_field_too_strong.txt`). (2) Second go: the law taken with the clock averaged over the packet; in a field going as one over the distance a packet that only spreads lowers that average, so the law came out twice too fast on both nets (`log_second_go_mean_clock.txt`). The result uses the clock at the packet's middle. (3) Stopped after two rounds on the liquid lag, as the rule says.

**Reading, after run 1225.** A random net that stays as it is has no sameness from place to place, so it need not keep a body's momentum: it acts as a medium. The lag here and the wandering of a lone body in run 1225 both fit that. Not shown.
