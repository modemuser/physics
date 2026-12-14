# Run 2445: cleanup after the balanced link order (and the shake that follows)

Stale since run 2436 (the default link order became 'forward then mirror', length 8): the observer's durations
(spacetime.durations, modem.durations) were written for 't mod 4' (t % 4 in the code): period 60, link share 15.

Cleaned: the link order is a parameter of every duration (the modem's, modem.links). Under the default order the
observer's period is lcm(30, 8) = 120, the machine's year, and each link gets 30 ticks, every tick of the day exactly
once (link 0 gets t = 0, 5 mod 8: all evens and all odds of the day once each). So over a period every root moves its day
sum on every link, c_j = f, and only the steady clock is seen. The 't mod 4' values (60, 15, c_j = 15 (f/30 - (sigma/2)
(-1)^j)) stay as tests with the order named.

Found in the cleanup: nuclei.force.period_product (run 2423) rested on 't mod 4'. Under the default order every
nucleon moves (-3, -3, -3, -3) a year and the product of two periods is -12 f f' = -108 for every pair: the isospin term
900 t3 t3' is gone. The module is pinned to 't mod 4' (ORDER, PERIOD) and a test states the default-order value; which
order the nuclear force is read in is open.

Not changed: machine.plate keeps 't mod 4' (the plate's own order, named in modem.links). modem.e12_tick reads the
machine's W from the modem side.
