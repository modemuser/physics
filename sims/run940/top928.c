/* Run 928: RK4 for the generalised Euler top dM_c/dt = sum_{a<b} g_abc M_a M_b,
   g_abc = f_abc (1/I_b - 1/I_a) (the halved form of run 905's world905.Top.rhs).
   Advances R replicas (row-major M, R x D) by nsteps steps of size dt, in place. */
#include <stdlib.h>
#include <string.h>

static void rhs(int D, int nnz, const int *a, const int *b, const int *c, const double *g,
                const double *M, double *out) {
    memset(out, 0, sizeof(double) * D);
    for (int i = 0; i < nnz; i++) out[c[i]] += g[i] * M[a[i]] * M[b[i]];
}

void rk4_run(int D, int nnz, const int *a, const int *b, const int *c, const double *g,
             double *M, int R, double dt, int nsteps) {
    double *k1 = malloc(sizeof(double) * D * 5);
    double *k2 = k1 + D, *k3 = k2 + D, *k4 = k3 + D, *tmp = k4 + D;
    for (int r = 0; r < R; r++) {
        double *m = M + (size_t)r * D;
        for (int s = 0; s < nsteps; s++) {
            rhs(D, nnz, a, b, c, g, m, k1);
            for (int i = 0; i < D; i++) tmp[i] = m[i] + 0.5 * dt * k1[i];
            rhs(D, nnz, a, b, c, g, tmp, k2);
            for (int i = 0; i < D; i++) tmp[i] = m[i] + 0.5 * dt * k2[i];
            rhs(D, nnz, a, b, c, g, tmp, k3);
            for (int i = 0; i < D; i++) tmp[i] = m[i] + dt * k3[i];
            rhs(D, nnz, a, b, c, g, tmp, k4);
            for (int i = 0; i < D; i++) m[i] += dt / 6.0 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
        }
    }
    free(k1);
}
