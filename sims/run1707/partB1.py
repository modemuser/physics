import sys, math
sys.path.insert(0, "<local-path>")
exec(open("<local-path>").read().split("rng = np.random")[0].replace("print(", "(lambda *a, **k: None)("))
# Coxeter planes: eigen decomposition of c in Euclid frame
Ce = Ln.T @ np.array(T8, dtype=float) @ np.linalg.inv(Ln.T)
ev, V = np.linalg.eig(Ce)
planes = {}
for m in (1, 7, 11, 13):
    k = int(np.argmin(abs(ev - np.exp(2j*np.pi*m/30)))); v = V[:, k]; v /= np.linalg.norm(v)
    a = v.real/np.linalg.norm(v.real); b = v.imag - (a@v.imag)*a; b /= np.linalg.norm(b); planes[m] = (a, b)
def bands(U): 
    e = np.linalg.eigvals(U); return np.sort(np.angle(e))
Sh = np.roll(np.eye(30), 1, axis=0); s = np.ones(30)/math.sqrt(30); Gc = 2*np.outer(s, s)-np.eye(30)
def Dm(x): return np.diag(np.exp(1j*(rho @ x)))
U2 = lambda x: Gc@Sh@Dm(x)
b0 = bands(U2(np.zeros(8)))
for m in (1, 7, 11, 13):
    u = planes[m][0]
    lam = 0.05
    b = bands(U2(lam*u))
    # pair bands by nearest (bands are separated by 2pi/30 >> shifts)
    d = np.array([ (b[i]-b0[i]+np.pi)%(2*np.pi)-np.pi for i in range(30)])
    print("plane", m, "band shift / lam^2, listed by band phase in units 2pi/30:")
    print("   ", [(round(b0[i]/(2*np.pi/30)), round(d[i]/lam**2, 4)) for i in range(30) if abs(d[i]) > 1e-9])
