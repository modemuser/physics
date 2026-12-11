import numpy as np
rng = np.random.default_rng(1174)
for nrow in (2, 5, 10):
    T = np.zeros(20000); 
    for i in range(20000):
        k = 0; t = 0
        while k < nrow:
            t += 1; k = k + 1 if (k == 0 or rng.random() < 0.5) else k - 1
        T[i] = t
    print("A. wandering through %2d: mean time %.3f +- %.3f; n^2 = %d" % (nrow, T.mean(), T.std() / np.sqrt(len(T)), nrow ** 2))
om = 0.5005; x = 2 * om - 1
for m in (1, 2, 4, 16, 64, 1024):
    stuff = (m * (m - 1) * om ** 2 + m * om) / (m * (m - 1) * 0.25 + m * 0.5)
    meet = (om / 0.5) ** 2 if m >= 2 else float("nan")
    print("B. %4d things a cell: ruler against far away by stuffing %.8f (slope over 2: %.4f; m/(m+1) = %.4f); by meetings %s" % (m, stuff, (stuff - 1) / x / 2, m / (m + 1), "none (one thing meets nothing)" if m < 2 else "%.8f (slope over 2: %.4f)" % (meet, (meet - 1) / x / 2)))
