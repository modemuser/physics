"""The modem (E9, degenerate form): between what is counted and what is measured.

Two operations, each read both ways, modulation and projection; what they produce stands on the screen, and an
observer reads the screen through a lens set by their depth:
    modulation   bits to waves: the day's steady part and three carriers of period 2, 3, 5 (the tick's own parts),
                 P_d = (1/30) sum_t c_d(t) w^t
    projection   counts to clock, ruler and interval: alpha + omega = 1, u = omega - alpha = sin theta = tanh phi
                 (Mercator), N = alpha/omega, psi^2 = (2 omega)^2, interval 1 - u^2 = 4 alpha omega
    screen       the tick's eigenspaces, Sigma, Lambda, nine-cells, the five-fold split and lift to E12's links
    lens         how an observer at depth y combines the carriers: w_d(y) = sech(y)^(2d), the fish-eye, zero modes

The observer (physics.observer) sits on the far side of the lens; physics.observer.pipeline runs machine -> modem -> view.
"""
