"""C1. The walk along one line, cos w = cos m cos q, in a uniform electric field.
Two gauges: (A) link phases theta(t) = -qE t on every link (right-mover e^{i theta}, left-mover e^{-i theta});
(phi) a phase per step e^{-i q phi(x)} with phi = -E x.  Packet against the law averaged over its momenta."""
import numpy as np, json
def make(m, Nx):
    c, s = np.cos(m), np.sin(m)
    return c, s
def step(psi, m, theta=0.0, phase=None):
    c, s = np.cos(m), np.sin(m)
    up, dn = psi
    # move: up goes right (crossing link n->n+1 with e^{i theta}), dn goes left (e^{-i theta})
    up = np.roll(up, 1)*np.exp(1j*theta); dn = np.roll(dn, -1)*np.exp(-1j*theta)
    # coin
    u2 = c*up - 1j*s*dn; d2 = -1j*s*up + c*dn
    out = np.array([u2, d2])
    if phase is not None: out = out*phase
    return out
def Wq(q, m):
    c, s = np.cos(m), np.sin(m)
    C = np.array([[c, -1j*s], [-1j*s, c]]); S = np.diag([np.exp(-1j*q), np.exp(1j*q)])
    return C@S
def band(q, m):
    ev, V = np.linalg.eig(Wq(q, m)); w = -np.angle(ev); i = np.argmax(w)  # positive-energy branch
    return w[i], V[:, i]
def run(m, qE, q0, sx, Nx, T, gauge):
    n = np.arange(Nx); x0 = Nx//2
    qs = 2*np.pi*np.fft.fftfreq(Nx)
    sq = 1/(2*sx)
    amp = np.exp(-(((qs - q0 + np.pi) % (2*np.pi)) - np.pi)**2/(4*sq**2))
    sel = amp > 1e-12
    ck = np.zeros((2, Nx), complex); vref = band(q0, m)[1]
    for j in np.where(sel)[0]:
        w, v = band(qs[j], m); v = v*np.exp(-1j*np.angle(v@vref.conj()))
        ck[:, j] = amp[j]*v*np.exp(-1j*qs[j]*x0)
    psi = np.fft.ifft(ck, axis=1)*Nx; psi /= np.sqrt((abs(psi)**2).sum())
    phase = np.exp(1j*qE*(n - x0)) if gauge == 'phi' else None   # e^{-i q phi}, phi = -E x
    xs = []
    for t in range(T+1):
        rho = (abs(psi)**2).sum(0); xs.append((rho*(n - x0)).sum())
        if t < T:
            psi = step(psi, m, theta=(-qE*t if gauge == 'A' else 0.0), phase=phase)
    # the law averaged over the packet's momenta: q(t) = q + qE t, x(t) = sum of v(q(t'))
    wts = amp[sel]**2; wts /= wts.sum(); qq = qs[sel]
    def v(q):
        h = 1e-6; return (band(q+h, m)[0] - band(q-h, m)[0])/(2*h)
    vv = np.array([[v(q + qE*t) for q in qq] for t in range(T)])
    xlaw = np.concatenate([[0], np.cumsum(vv@wts)])
    return np.array(xs), xlaw
out = {}
for m in (0.3, 0.8):
    for gauge in ('A', 'phi'):
        qE = 1e-3; T = 200
        xs, xl = run(m, qE, 0.0, 30.0, 6000, T, gauge)
        a_meas = 2*xs[-1]/T**2; a_rest = qE/np.tan(m)
        err = np.max(np.abs(xs - xl))
        print(f'm={m} gauge={gauge}: x(T)={xs[-1]:.6f}  law(avg)={xl[-1]:.6f}  max|x-law|={err:.2e}  2x/T^2={a_meas:.6e}  qE cot m={a_rest:.6e} ratio {a_meas/a_rest:.5f}')
        out[f'm{m}_{gauge}'] = dict(xT=xs[-1], lawT=xl[-1], maxdev=err, a_meas=a_meas, qE_cot_m=a_rest)
# free packet control
xs, xl = run(0.3, 0.0, 0.0, 30.0, 6000, 200, 'A'); print('free control: x(T)', xs[-1], 'law', xl[-1])
# moving packet
xs, xl = run(0.5, 2e-3, 0.4, 30.0, 6000, 200, 'A'); print('moving q0=0.4, m=0.5, qE=2e-3: x(T)', xs[-1], 'law', xl[-1], 'max dev', np.max(abs(xs-xl)))
out['moving'] = dict(xT=xs[-1], lawT=xl[-1], maxdev=float(np.max(abs(xs-xl))))
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)
