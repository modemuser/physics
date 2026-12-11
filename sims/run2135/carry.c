/* run2135: eight links as carry streams (sigma-delta in time, WAL-134's carry rule per link).
   Part A: test body around a source at rest (non-exchange: run2131's reading and geodesic; exchange: Tom's momentum counts).
   Part B: two bodies, rule 0 = B-phi-N on eight links (boosted field read on links), rule 1 = exchange (static slid field, Hamiltonian).
   Build: cc -O2 -shared -fPIC -o carry.so carry.c -lm                                                                         */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static double S8[8][3];
static int inited = 0;
static void init8(void) {
    if (inited) return;
    double q = 1.0 / sqrt(3.0); int k = 0;
    for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) for (int c = 0; c < 2; c++) {
        S8[k][0] = a ? -q : q; S8[k][1] = b ? -q : q; S8[k][2] = c ? -q : q; k++; }
    inited = 1;   /* order as itertools.product((1,-1),repeat=3): link k and 7-k opposite; line j = k (k<4, sign +), 7-k (k>=4, sign -) */
}
static inline double dot3(const double *a, const double *b) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; }

/* coordinate acceleration in the static isotropic modem metric (run2131 geo_static) */
static void geo(double u, const double *gu, const double *v, double *a) {
    double N = (1 - u) / (1 + u), psi = 1 + u, f = -2.0 / ((1 + u) * (1 + u));
    double gN[3] = {f * gu[0], f * gu[1], f * gu[2]};
    double vg = dot3(v, gu), v2 = dot3(v, v), vgN = dot3(v, gN), p4 = psi * psi * psi * psi;
    for (int i = 0; i < 3; i++)
        a[i] = -(N / p4) * gN[i] - (2 / psi) * (2 * v[i] * vg - v2 * gu[i]) + v[i] * 2 * vgN / N;
}

/* simple xorshift for random starts */
static uint64_t rs = 88172645463325252ULL;
static double urand(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (rs >> 11) * (1.0 / 9007199254740992.0); }

static void start_rem(double *r, int n, int mode) {
    for (int k = 0; k < n; k++) r[k] = mode == 0 ? 0.0 : (mode == 1 ? 0.5 : urand());
}

/* ============================== Part A ============================== */
/* outputs:
   samp[ns*7]: t, x, y, z, vx, vy, vz (exch: px, py, pz in place of v) every 'every' ticks
   win[nW*4]: per window length: sum |mean e|^2, count, sum (mean e.r)^2, sum (mean e.t)^2   (e = (a - a_s)/|a_N|)
   spec[nspec*2]: radial and tangential e per tick from spec_skip
   diag[16]: 0 max|J|/v_c, 1..3 J final /v_c, 4 mean e.r, 5 mean e.t, 6 ticks, 7 int check failures, 8 max in flight count,
             9 mean level counts fired per link per tick, 10 mean K phi, 11 mean u_hat g_hat radial / (u g) , 12 final in flight (count, radial sum) */
int runA(double M, double a, double e, double K, double ell, long T, double norb, int r0mode, unsigned long seed,
         int levmode, int exch, long every, double *samp, long nsmax, double *win, const long *Wl, int nW,
         double *spec, long nspec, long spec_skip, double *diag) {
    init8(); if (seed) rs = seed * 2654435761ULL + 1;
    int carry = K > 0; double Ku = carry ? K : 1.0;
    double P = 2 * M_PI * sqrt(a * a * a / M), dt = P / T, vc = sqrt(M / a);
    double x[3] = {a * (1 + e), 0, 0}, v[3] = {0, sqrt(M * (1 - e) / (a * (1 + e))), 0};
    double r[8]; start_rem(r, 8, r0mode);
    long nt = (long)(norb * T), ns = 0;
    double J[3] = {0, 0, 0}, Jmax = 0, sumer = 0, sumet = 0, sumfire = 0, sumKphi = 0, sumug = 0, sumug_s = 0;
    double *wsum = calloc(3 * nW, sizeof(double)); long *wcnt = calloc(nW, sizeof(long));
    for (int w = 0; w < 4 * nW; w++) win[w] = 0;
    /* exchange state */
    double p[3] = {0, 0, 0}, lev_prev = 0, pchi = 3 * dt / (4 * ell * Ku);
    long nb[4] = {0, 0, 0, 0}, nsrc[4] = {0, 0, 0, 0}; long Rn = 0; long *ring = NULL; long intfail = 0, maxfl = 0;
    if (exch) {
        double ph[8], s = 0; for (int k = 0; k < 8; k++) { double y[3]; for (int i = 0; i < 3; i++) y[i] = x[i] + ell * S8[k][i];
            ph[k] = atanh(M / (2 * sqrt(dot3(y, y)))); s += ph[k]; }
        lev_prev = s / 8; double u = tanh(lev_prev), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4);
        double g = 1 / sqrt(N * N - p4 * dot3(v, v)); for (int i = 0; i < 3; i++) p[i] = p4 * v[i] * g;
        Rn = (long)(2.0 * a * (1 + e) / dt) + 8; ring = calloc(Rn * 4, sizeof(long));
    }
    for (long t = 0; t < nt; t++) {
        double xh[3], ph[8], vm[3], acc[3], acs[3];
        if (exch) { double u = tanh(lev_prev), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4), S = sqrt(1 + dot3(p, p) / p4);
                    for (int i = 0; i < 3; i++) { v[i] = N * p[i] / (p4 * S); xh[i] = x[i] + v[i] * dt / 2; } }
        else for (int i = 0; i < 3; i++) xh[i] = x[i] + v[i] * dt / 2;
        double phs = 0;
        for (int k = 0; k < 8; k++) { double y[3]; for (int i = 0; i < 3; i++) y[i] = xh[i] + ell * S8[k][i];
            ph[k] = atanh(M / (2 * sqrt(dot3(y, y)))); phs += ph[k]; }
        double lev_s = phs / 8, rr = sqrt(dot3(xh, xh)), aN = M / (rr * rr), rh[3] = {xh[0] / rr, xh[1] / rr, xh[2] / rr};
        double th[3] = {-rh[1], rh[0], 0};
        double b[8], gs[3] = {0, 0, 0}, gc[3] = {0, 0, 0}, levc = 0;
        double kap = 1.0;
        if (exch) { double u = tanh(lev_s), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4), p2 = dot3(p, p), S = sqrt(1 + p2 / p4);
                    double W = 2 * N * (S + p2 * (1 - u * u) / (pow(psi, 5) * S)); kap = W / 2; }
        for (int k = 0; k < 8; k++) {
            double in = kap * Ku * ph[k]; sumKphi += Ku * ph[k] / 8;
            if (carry) { double yv = r[k] + in; b[k] = floor(yv); r[k] = yv - b[k]; } else b[k] = in;
            sumfire += b[k] / 8;
            for (int i = 0; i < 3; i++) { gc[i] += b[k] * S8[k][i]; gs[i] += in * S8[k][i]; }
            levc += b[k];
        }
        if (!exch) {
            double c = 3 / (8 * ell) / Ku;
            for (int i = 0; i < 3; i++) { gc[i] *= c; gs[i] *= c; }
            levc = levc / (8 * Ku); if (levmode == 1) levc = lev_s;
            double uc = tanh(levc), us = tanh(lev_s), guc[3], gus[3], a1[3];
            for (int i = 0; i < 3; i++) { guc[i] = (1 - uc * uc) * gc[i]; gus[i] = (1 - us * us) * gs[i]; }
            sumug += uc * dot3(gc, rh); sumug_s += us * dot3(gs, rh);
            geo(uc, guc, v, a1); for (int i = 0; i < 3; i++) vm[i] = v[i] + a1[i] * dt / 2;
            geo(uc, guc, vm, acc); geo(us, gus, vm, acs);
            for (int i = 0; i < 3; i++) { v[i] += acc[i] * dt; x[i] = xh[i] + v[i] * dt / 2; }
        } else {
            for (int i = 0; i < 3; i++) { acc[i] = pchi * gc[i] / dt; acs[i] = pchi * gs[i] / dt; p[i] += pchi * gc[i]; }
            if (carry) {
                long slot_now = t % Rn;
                for (int j = 0; j < 4; j++) { nsrc[j] += ring[slot_now * 4 + j]; ring[slot_now * 4 + j] = 0; }
                for (int k = 0; k < 8; k++) { long bk = (long)b[k]; if (!bk) continue;
                    int j = k < 4 ? k : 7 - k, sg = k < 4 ? 1 : -1;
                    nb[j] += sg * bk;
                    double y[3]; for (int i = 0; i < 3; i++) y[i] = xh[i] + ell * S8[k][i];
                    long dl = (long)llround(sqrt(dot3(y, y)) / dt); if (dl < 1) dl = 1; if (dl >= Rn) dl = Rn - 1;
                    ring[((t + dl) % Rn) * 4 + j] -= sg * bk; }
                long fl = 0;
                if (t % (Rn > 97 ? Rn : 97) == 0 || t == nt - 1) for (int j = 0; j < 4; j++) { long sr = 0; for (long q = 0; q < Rn; q++) sr += ring[q * 4 + j];
                    if (nb[j] + nsrc[j] + sr != 0) intfail++; fl += labs(sr); }
                if (fl > maxfl) maxfl = fl;
            }
            double u = tanh(lev_s), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4), S = sqrt(1 + dot3(p, p) / p4);
            for (int i = 0; i < 3; i++) { v[i] = N * p[i] / (p4 * S); x[i] = xh[i] + v[i] * dt / 2; }
            lev_prev = lev_s;
        }
        /* diagnostics */
        double ev[3]; for (int i = 0; i < 3; i++) { ev[i] = (acc[i] - acs[i]) / aN; J[i] += (acc[i] - acs[i]) * dt; }
        double jm = sqrt(dot3(J, J)) / vc; if (jm > Jmax) Jmax = jm;
        double er = dot3(ev, rh), et = dot3(ev, th); sumer += er; sumet += et;
        if (t >= spec_skip && t < spec_skip + nspec) { spec[2 * (t - spec_skip)] = er; spec[2 * (t - spec_skip) + 1] = et; }
        for (int w = 0; w < nW; w++) {
            wsum[3 * w] += ev[0]; wsum[3 * w + 1] += ev[1]; wsum[3 * w + 2] += ev[2]; wcnt[w]++;
            if (wcnt[w] == Wl[w]) { double m0 = wsum[3 * w] / Wl[w], m1 = wsum[3 * w + 1] / Wl[w], m2 = wsum[3 * w + 2] / Wl[w];
                double mr = m0 * rh[0] + m1 * rh[1] + m2 * rh[2], mt = m0 * th[0] + m1 * th[1];
                win[4 * w] += m0 * m0 + m1 * m1 + m2 * m2; win[4 * w + 1] += 1; win[4 * w + 2] += mr * mr; win[4 * w + 3] += mt * mt;
                wsum[3 * w] = wsum[3 * w + 1] = wsum[3 * w + 2] = 0; wcnt[w] = 0; }
        }
        if ((t + 1) % every == 0 && ns < nsmax) {
            double *o = samp + 7 * ns; o[0] = (t + 1) * dt; o[1] = x[0]; o[2] = x[1]; o[3] = x[2];
            if (exch) { o[4] = p[0]; o[5] = p[1]; o[6] = p[2]; } else { o[4] = v[0]; o[5] = v[1]; o[6] = v[2]; }
            ns++;
        }
    }
    diag[0] = Jmax; diag[1] = J[0] / vc; diag[2] = J[1] / vc; diag[3] = J[2] / vc; diag[4] = sumer / nt; diag[5] = sumet / nt;
    diag[6] = nt; diag[7] = intfail; diag[8] = maxfl; diag[9] = sumfire / nt; diag[10] = sumKphi / nt; diag[11] = sumug_s != 0 ? sumug / sumug_s : 0;
    diag[12] = ns;
    free(wsum); free(wcnt); if (ring) free(ring);
    return (int)ns;
}

/* ============================== Part B ============================== */
/* boosts: A = I + ((g-1)/V^2) V V^T maps lab displacement to rest displacement (lab-simultaneous) */
static void boostvec(const double *V, const double *d, double *out, double sgn_g) {
    (void)sgn_g; double V2 = dot3(V, V); if (V2 == 0) { memcpy(out, d, 3 * sizeof(double)); return; }
    double g = 1 / sqrt(1 - V2), c = (g - 1) / V2 * dot3(V, d); for (int i = 0; i < 3; i++) out[i] = d[i] + c * V[i];
}
/* rest-frame acceleration ar of a body with lab velocity w in the boosted static field (u, gu in rest frame) of a source moving with V */
static void boosted_acc(double u, const double *gu_r, const double *w, const double *V, double *a) {
    double V2 = dot3(V, V), g = 1 / sqrt(1 - V2), c = V2 > 0 ? (g - 1) / V2 : 0;
    double Vw = dot3(V, w), U0 = g * (1 - Vw), Us[3], vr[3], ar[3];
    for (int i = 0; i < 3; i++) Us[i] = w[i] + c * Vw * V[i] - g * V[i];
    for (int i = 0; i < 3; i++) vr[i] = Us[i] / U0;
    geo(u, gu_r, vr, ar);
    double Vvr = dot3(V, vr), Var = dot3(V, ar), D10 = g * (1 + Vvr), D1[3], D20 = g * Var, D2[3];
    for (int i = 0; i < 3; i++) { D1[i] = vr[i] + c * Vvr * V[i] + g * V[i]; D2[i] = ar[i] + c * Var * V[i]; }
    for (int i = 0; i < 3; i++) a[i] = (D2[i] * D10 - D1[i] * D20) / (D10 * D10 * D10);
}
/* read source j's slid boosted field on body i's eight links. Returns phi_k (8), r, mj' */
static void read_links_B(const double *xi, const double *xj, double mi, double mj, const double *V, double ell, double *ph, double *rc) {
    double d[3] = {xi[0] - xj[0], xi[1] - xj[1], xi[2] - xj[2]}, r = sqrt(dot3(d, d)), mjp = mj * exp(-mi / r);
    for (int k = 0; k < 8; k++) { double dk[3], xr[3]; for (int i = 0; i < 3; i++) dk[i] = d[i] + ell * S8[k][i];
        boostvec(V, dk, xr, 1); ph[k] = mjp / (2 * sqrt(dot3(xr, xr))); }
    *rc = r;
}
/* acceleration of body i from level lev and lab slope g_lab, velocities w (body), V (source); plus the +4 m m/r^3 term */
static void accB_from(double lev, const double *glab, const double *w, const double *V, const double *d, double r, double mi, double mj, double *a) {
    double V2 = dot3(V, V), gr[3];
    if (V2 > 0) { double g = 1 / sqrt(1 - V2), c = (1 / g - 1) / V2 * dot3(V, glab); for (int i = 0; i < 3; i++) gr[i] = glab[i] + c * V[i]; }
    else memcpy(gr, glab, 3 * sizeof(double));
    double u = tanh(lev), gu[3]; for (int i = 0; i < 3; i++) gu[i] = (1 - u * u) * gr[i];
    boosted_acc(u, gu, w, V, a);
    double f = 4 * (mj / r) * mi / (r * r * r); for (int i = 0; i < 3; i++) a[i] += f * d[i];
}
/* smooth eight-link B-phi-N acceleration, for validation against run2131 rules.B_acc(fmode=1, smode=2) */
void accB_smooth(const double *x /*2x3*/, const double *v /*2x3*/, const double *m, double ell, double *a /*2x3*/) {
    init8();
    for (int i = 0; i < 2; i++) { int j = 1 - i; double ph[8], r, lev = 0, gl[3] = {0, 0, 0};
        read_links_B(x + 3 * i, x + 3 * j, m[i], m[j], v + 3 * j, ell, ph, &r);
        for (int k = 0; k < 8; k++) { lev += ph[k] / 8; for (int q = 0; q < 3; q++) gl[q] += 3 / (8 * ell) * ph[k] * S8[k][q]; }
        double d[3] = {x[3 * i] - x[3 * j], x[3 * i + 1] - x[3 * j + 1], x[3 * i + 2] - x[3 * j + 2]};
        accB_from(lev, gl, v + 3 * i, v + 3 * j, d, r, m[i], m[j], a + 3 * i); }
}

/* samp per sample (rule 0): t, x1(3), x2(3), v1(3), v2(3)  = 13 ; rule 1 adds p1(3), p2(3), inflight(3) = 22
   diag: 0 int check failures, 1 max in-flight count (sum |lines|), 2 ticks, 3 mean e.r body 1, 4 mean e.r body 2, 5 max |J|/v_N */
int runB(double m1, double m2, double a, double e, double K, double ell, long T, double norb, int rule, int delay, int r0mode,
         unsigned long seed, long every, double *samp, long nsmax, int nsw, double *diag) {
    init8(); if (seed) rs = seed * 2654435761ULL + 1;
    int carry = K > 0; double Ku = carry ? K : 1.0, M = m1 + m2, m[2] = {m1, m2};
    double P = 2 * M_PI * sqrt(a * a * a / M), dt = P / T, vN = sqrt(M / a);
    double ra = a * (1 + e), vrel = sqrt(M * (1 - e) / (a * (1 + e)));
    double x[2][3] = {{-m2 / M * ra, 0, 0}, {m1 / M * ra, 0, 0}}, v[2][3] = {{0, -m2 / M * vrel, 0}, {0, m1 / M * vrel, 0}};
    double r[2][8]; start_rem(r[0], 8, r0mode); start_rem(r[1], 8, r0mode);
    long nt = (long)(norb * T), ns = 0, intfail = 0, maxfl = 0;
    double sumer[2] = {0, 0}, J[2][3] = {{0}}, Jmax = 0;
    /* exchange */
    double p[2][3] = {{0}}, lev[2] = {0, 0}, pchi = 3 * M * dt / (16 * ell * Ku), infl[3] = {0, 0, 0};
    long n[2][4] = {{0}}; long Rn = 0; double dlsum = 0, dlcnt = 0; long *ringi = NULL; double *ringd = NULL;
    if (rule == 1) {
        for (int i = 0; i < 2; i++) { int j = 1 - i; double ph[8], rc, z[3] = {0, 0, 0}, s = 0; read_links_B(x[i], x[j], m[i], m[j], z, ell, ph, &rc);
            for (int k = 0; k < 8; k++) s += ph[k] / 8; lev[i] = s;
            double u = tanh(s), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4), g = 1 / sqrt(N * N - p4 * dot3(v[i], v[i]));
            for (int q = 0; q < 3; q++) p[i][q] = m[i] * p4 * v[i][q] * g; }
        Rn = (long)(2.5 * a * (1 + e) / dt) + 8; ringi = calloc(Rn * 2 * 4, sizeof(long)); ringd = calloc(Rn * 2 * 3, sizeof(double));
    }
    for (long t = 0; t < nt; t++) {
        double xh[2][3];
        if (rule == 1) for (int i = 0; i < 2; i++) { double u = tanh(lev[i]), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4),
                S = sqrt(m[i] * m[i] + dot3(p[i], p[i]) / p4); for (int q = 0; q < 3; q++) { v[i][q] = N * p[i][q] / (p4 * S); } }
        for (int i = 0; i < 2; i++) for (int q = 0; q < 3; q++) xh[i][q] = x[i][q] + v[i][q] * dt / 2;
        if (rule == 0 || rule == 2) {
            double levc[2], gc[2][3], levs[2], gs[2][3], rc[2], d[2][3], a1[2][3], acc[2][3], acs[2][3];
            for (int i = 0; i < 2; i++) { int j = 1 - i; double ph[8];
                read_links_B(xh[i], xh[j], m[i], m[j], v[j], ell, ph, &rc[i]);
                for (int q = 0; q < 3; q++) { d[i][q] = xh[i][q] - xh[j][q]; gc[i][q] = 0; gs[i][q] = 0; } levc[i] = 0; levs[i] = 0;
                for (int k = 0; k < 8; k++) { double in = Ku * ph[k], b;
                    if (carry) { double yv = r[i][k] + in; b = floor(yv); r[i][k] = yv - b; } else b = in;
                    levc[i] += b / (8 * Ku); levs[i] += ph[k] / 8;
                    for (int q = 0; q < 3; q++) { gc[i][q] += 3 / (8 * ell) * b / Ku * S8[k][q]; gs[i][q] += 3 / (8 * ell) * ph[k] * S8[k][q]; } } }
            if (rule == 2) { levc[0] = levs[0]; levc[1] = levs[1]; }   /* rule 2: level from the input amount */
            for (int i = 0; i < 2; i++) { int j = 1 - i; accB_from(levc[i], gc[i], v[i], v[j], d[i], rc[i], m[i], m[j], a1[i]); }
            double vm[2][3]; for (int i = 0; i < 2; i++) for (int q = 0; q < 3; q++) vm[i][q] = v[i][q] + a1[i][q] * dt / 2;
            for (int i = 0; i < 2; i++) { int j = 1 - i; accB_from(levc[i], gc[i], vm[i], vm[j], d[i], rc[i], m[i], m[j], acc[i]);
                accB_from(levs[i], gs[i], vm[i], vm[j], d[i], rc[i], m[i], m[j], acs[i]); }
            for (int i = 0; i < 2; i++) { double aN = m[1 - i] / (rc[i] * rc[i]), rh[3]; for (int q = 0; q < 3; q++) rh[q] = d[i][q] / rc[i];
                double ev[3]; for (int q = 0; q < 3; q++) { ev[q] = (acc[i][q] - acs[i][q]) / aN; J[i][q] += (acc[i][q] - acs[i][q]) * dt; }
                sumer[i] += dot3(ev, rh); double jm = sqrt(dot3(J[i], J[i])) / vN; if (jm > Jmax) Jmax = jm;
                for (int q = 0; q < 3; q++) { v[i][q] += acc[i][q] * dt; x[i][q] = xh[i][q] + v[i][q] * dt / 2; } }
        } else {
            double ph[2][8], rc[2];
            for (int i = 0; i < 2; i++) { int j = 1 - i; double z[3] = {0, 0, 0}; read_links_B(xh[i], xh[j], m[i], m[j], z, ell, ph[i], &rc[i]); }
            long slot = t % Rn;
            for (int i = 0; i < 2; i++) { int j = 1 - i; double s = 0; for (int k = 0; k < 8; k++) s += ph[i][k] / 8; lev[i] = s;
                double u = tanh(s), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4), p2 = dot3(p[i], p[i]), S = sqrt(m[i] * m[i] + p2 / p4);
                double W = 2 * N * (S + p2 * (1 - u * u) / (pow(psi, 5) * S)), kap = W / M;
                for (int k = 0; k < 8; k++) { double in = kap * Ku * ph[i][k], b;
                    if (carry) { double yv = r[i][k] + in; b = floor(yv); r[i][k] = yv - b; } else b = in;
                    if (b == 0) continue;
                    int ln = k < 4 ? k : 7 - k, sg = k < 4 ? 1 : -1;
                    for (int q = 0; q < 3; q++) p[i][q] += pchi * b * S8[k][q];
                    if (carry) n[i][ln] += sg * (long)b;
                    if (!delay) { for (int q = 0; q < 3; q++) p[j][q] -= pchi * b * S8[k][q]; if (carry) n[j][ln] -= sg * (long)b; }
                    else {
                        double D[3]; for (int q = 0; q < 3; q++) D[q] = xh[j][q] - (xh[i][q] + (delay == 2 ? 0.0 : ell * S8[k][q]));   /* delay 2: one flight time for all links (centre to centre) */
                        double vv = dot3(v[j], v[j]), Dv = dot3(D, v[j]), D2 = dot3(D, D);
                        double tau = (Dv + sqrt(Dv * Dv + (1 - vv) * D2)) / (1 - vv);
                        long dl = (long)llround(tau / dt); if (dl < 1) dl = 1; if (dl >= Rn) dl = Rn - 1;
                        long sl = (t + dl) % Rn; dlsum += dl; dlcnt += 1;
                        for (int q = 0; q < 3; q++) { ringd[(sl * 2 + j) * 3 + q] -= pchi * b * S8[k][q]; infl[q] -= pchi * b * S8[k][q]; }
                        if (carry) ringi[(sl * 2 + j) * 4 + ln] -= sg * (long)b;
                    } } }
            if (delay) {   /* arrivals this tick (slot t; emitted with dl >= 1 so never the same tick) */
                for (int j = 0; j < 2; j++) { for (int q = 0; q < 3; q++) { p[j][q] += ringd[(slot * 2 + j) * 3 + q]; infl[q] -= ringd[(slot * 2 + j) * 3 + q];
                        ringd[(slot * 2 + j) * 3 + q] = 0; }
                    for (int l = 0; l < 4; l++) { n[j][l] += ringi[(slot * 2 + j) * 4 + l]; ringi[(slot * 2 + j) * 4 + l] = 0; } } }
            if (carry && (t % (Rn > 97 ? Rn : 97) == 0 || t == nt - 1)) { long fl = 0; for (int l = 0; l < 4; l++) { long sr = 0; if (delay) for (long q = 0; q < Rn; q++) sr += ringi[(q * 2) * 4 + l] + ringi[(q * 2 + 1) * 4 + l];
                    if (n[0][l] + n[1][l] + sr != 0) intfail++; fl += labs(sr); } if (fl > maxfl) maxfl = fl; }
            for (int i = 0; i < 2; i++) { double u = tanh(lev[i]), N = (1 - u) / (1 + u), psi = 1 + u, p4 = pow(psi, 4),
                    S = sqrt(m[i] * m[i] + dot3(p[i], p[i]) / p4);
                for (int q = 0; q < 3; q++) { v[i][q] = N * p[i][q] / (p4 * S); x[i][q] = xh[i][q] + v[i][q] * dt / 2; } }
        }
        if ((t + 1) % every == 0 && ns < nsmax) {
            double *o = samp + nsw * ns; o[0] = (t + 1) * dt;
            for (int q = 0; q < 3; q++) { o[1 + q] = x[0][q]; o[4 + q] = x[1][q]; o[7 + q] = v[0][q]; o[10 + q] = v[1][q]; }
            if (nsw >= 22) for (int q = 0; q < 3; q++) { o[13 + q] = p[0][q]; o[16 + q] = p[1][q]; o[19 + q] = infl[q]; }
            ns++;
        }
    }
    diag[0] = intfail; diag[1] = maxfl; diag[2] = nt; diag[3] = sumer[0] / nt; diag[4] = sumer[1] / nt; diag[5] = Jmax;
    diag[10] = dlcnt > 0 ? dlsum / dlcnt : 0; diag[11] = Rn; diag[6] = n[0][0]; diag[7] = n[0][1]; diag[8] = n[0][2]; diag[9] = n[0][3];
    if (ringi) free(ringi); if (ringd) free(ringd);
    return (int)ns;
}
