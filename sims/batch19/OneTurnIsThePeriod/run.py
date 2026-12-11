import sys
sys.dont_write_bytecode = True
import json
import cmath
import math
import sympy as sp

phi = sp.Symbol('phi')
M = sp.Symbol('M', positive=True)

# 1. Complex shift identities
res_tanh = sp.simplify(sp.tanh(phi + sp.I * sp.pi) - sp.tanh(phi))
res_cosh = sp.simplify(sp.cosh(phi + sp.I * sp.pi) + sp.cosh(phi))
res_sech = sp.simplify(sp.sech(phi + sp.I * sp.pi) + sp.sech(phi))
res_e2 = sp.simplify(sp.exp(-2 * (phi + sp.I * sp.pi)) - sp.exp(-2 * phi))
res_e4 = sp.simplify(sp.exp(-4 * (phi + sp.I * sp.pi / 2)) - sp.exp(-4 * phi))

# 2. Check t(phi) numerically on complex phi (Re phi > 0) for branch cut safety
def t_c(M_v, phi_c):
    e4 = cmath.exp(-4 * phi_c)
    return 8 * M_v * phi_c + 2 * M_v * cmath.log(1 - e4) - 2 * M_v / (1 - e4)

M_v = 1.5
max_err_t_pi = 0.0
max_err_t_half = 0.0
max_err_z = 0.0
for re_p in [0.05, 0.3, 1.0, 2.5]:
    for im_p in [-0.7, 0.0, 0.4, 1.2]:
        p = complex(re_p, im_p)
        dt1 = t_c(M_v, p + 1j * math.pi) - t_c(M_v, p)
        dt2 = t_c(M_v, p + 0.5j * math.pi) - t_c(M_v, p)
        max_err_t_pi = max(max_err_t_pi, abs(dt1 - 8j * math.pi * M_v))
        max_err_t_half = max(max_err_t_half, abs(dt2 - 4j * math.pi * M_v))
        # e^{i theta(phi)} = sech(phi) + i tanh(phi) vs i (e^phi - i)/(e^phi + i)
        z1 = 1.0 / cmath.cosh(p) + 1j * cmath.tanh(p)
        z2 = 1j * (cmath.exp(p) - 1j) / (cmath.exp(p) + 1j)
        max_err_z = max(max_err_z, abs(z1 - z2))

# 3. Fourier parity check under phi -> phi + i pi (theta -> pi - theta)
p0 = complex(0.7, 0.2)
c0 = 1.0 / cmath.cosh(p0)
s0 = cmath.tanh(p0)
c1 = 1.0 / cmath.cosh(p0 + 1j * math.pi)
s1 = cmath.tanh(p0 + 1j * math.pi)
# e^{i n theta} = (c + i s)^n
z0 = c0 + 1j * s0
z1 = c1 + 1j * s1

parity_rows = []
for n in range(1, 5):
    cos_n_0 = 0.5 * (z0**n + z0**(-n))
    cos_n_1 = 0.5 * (z1**n + z1**(-n))
    sin_n_0 = -0.5j * (z0**n - z0**(-n))
    sin_n_1 = -0.5j * (z1**n - z1**(-n))
    parity_rows.append((n, cos_n_1 / cos_n_0, sin_n_1 / sin_n_0))

# 4. Converse counterexample: H(t) = exp(-t/(4M)) is 8 pi i M periodic, check around phi -> 0+
ce_vals = []
for p_r in [0.5, 0.1, 0.02, 0.005]:
    tv = t_c(1.0, complex(p_r, 0.0)).real
    hv = math.exp(-tv / 4.0)
    ce_vals.append((p_r, tv, hv))

lines = [
    "=== T3: OneTurnIsThePeriod ===",
    f"tanh(phi + i*pi) - tanh(phi) = {res_tanh}",
    f"cosh(phi + i*pi) + cosh(phi) = {res_cosh}",
    f"sech(phi + i*pi) + sech(phi) = {res_sech}",
    f"exp(-2(phi + i*pi)) - exp(-2*phi) = {res_e2}",
    f"exp(-4(phi + i*pi/2)) - exp(-4*phi) = {res_e4}",
    f"max_err |t(phi + i*pi) - t(phi) - 8*pi*i*M| (Re>0): {max_err_t_pi:.3e}",
    f"max_err |t(phi + i*pi/2) - t(phi) - 4*pi*i*M| (Re>0): {max_err_t_half:.3e}",
    f"max_err |sech(phi)+i*tanh(phi) - i*(e^phi-i)/(e^phi+i)|: {max_err_z:.3e}",
    "\nFourier mode ratios under phi -> phi + i*pi (theta -> pi - theta):",
]
for n, cr, sr in parity_rows:
    lines.append(f"  n={n}: cos(n theta')/cos(n theta) = {cr.real:+.6f}{cr.imag:+.2e}j, sin(n theta')/sin(n theta) = {sr.real:+.6f}{sr.imag:+.2e}j")

lines.append("\nConverse counterexample H(t) = exp(-t/(4M)) near phi -> 0+ (theta -> 0):")
for p_r, tv, hv in ce_vals:
    lines.append(f"  phi={p_r:.3f}: t/M={tv:10.4f}, exp(-t/(4M))={hv:.6e}")

out = "\n".join(lines) + "\n"
with open("sims/batch19/OneTurnIsThePeriod/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/OneTurnIsThePeriod/results.json", "w") as f:
    json.dump({
        "max_err_t_pi": max_err_t_pi,
        "max_err_t_half": max_err_t_half,
        "max_err_z": max_err_z,
        "parity_rows": [(n, cr.real, sr.real) for n, cr, sr in parity_rows],
    }, f, indent=2)
print(out)
