import numpy as np, math
vals = []
for N in (64, 128, 256):
    q = (np.arange(N) + 0.5) * np.pi / N        # one octant by symmetry, midpoints
    c = np.cos(q); s = 0.0
    for i in range(N):
        s += float((1.0 / (1.0 - c[i] * c.reshape(N, 1) * c.reshape(1, N))).sum())
    vals.append(s / N ** 3); print("grid %d: G0 = %.6f" % (N, vals[-1]))
ext = vals[-1] + (vals[-1] - vals[-2])          # error goes as 1/N
G0 = ext; print("extrapolated: %.5f; Watson's body-centred number Gamma(1/4)^4/(4 pi^3) = %.6f" % (ext, math.gamma(0.25) ** 4 / (4 * math.pi ** 3)))
W = math.gamma(0.25) ** 4 / (4 * math.pi ** 3)
print("with Watson's number: h1 = %.5f; smallest body's far mass 4/(pi G0) = %.5f cells; its wall at %.5f of a cell; g = 8/(pi^2 G0) = %.5f; phase for a bit pi G0 = %.5f" % (1 / (2 * W), 4 / (math.pi * W), 2 / (math.pi * W), 8 / (math.pi ** 2 * W), math.pi * W))
print("run 1166's box value 1.3536 over Watson's: %.4f" % (1.3536 / W))
