# Run 1209: a walk whose turning follows the clock

24 Nov 2026.

## Set-up
One line. Amplitudes R (goes one cell forward a tick) and L (one cell back). Each tick: turn
(R, L) -> (c R - i s L, -i s R + c L) with angle m N(x), then go. Clock N = 1 - g (x - x0). Packet at
rest (R = L, width 80). Speed read as (sum |R|^2 - sum |L|^2)/(total) where the clock at the packet's
mean place has dropped to 0.95 .. 0.4 of its start.

## Prediction
The packet falls towards the smaller clock with speed sqrt(1 - (N/N0)^2); nothing about a pull put in.

## Results: HELD
 m = 0.3, g = 2e-4: 0.3097 0.4328 0.5941 0.7106 0.7966 0.8632 0.9144 (Einstein 0.3123 0.4359 0.6000
 0.7141 0.8000 0.8660 0.9165). g = 1e-4 the same to 3 figures. m = 0.6: 1 to 5% lower.
 Found after: the walk's own law on whole ticks, v^2 = 1 - sin^2(mN)/sin^2(mN0), fits both masses to
 0.1 .. 0.6%. Total amount kept to 1e-14.

## Limits
One line; light at one cell a tick everywhere, so the ruler does not appear. Read every 20 ticks.
