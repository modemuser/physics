"""Run 1234: build the movie page from the saved frames.  Writes sims/run1234/movie.html."""
import numpy as np, base64, json
L = np.load('sims/run1234/line.npz'); S = np.load('sims/run1234/frames.npz')
prof = L['prof']; rows = L['rows']; x = L['x']; keep = x >= 0; prof = prof[:, keep]; xs = x[keep]
pm = prof.max(); p8 = np.clip(np.sqrt(prof / pm) * 255, 0, 255).astype(np.uint8)
fr = S['frames']; fm = fr.max(); f8 = np.clip(np.sqrt(fr / fm) * 255, 0, 255).astype(np.uint8); srow = S['rows']
data = {'line': {'n': int(p8.shape[0]), 'w': int(p8.shape[1]), 'dx': float(xs[1] - xs[0]), 'RH': float(L['RH']), 'R0': float(L['R0']),
                 'tick': rows[:, 0].astype(int).tolist(), 'mid': np.round(rows[:, 1], 2).tolist(), 'wr': np.round(rows[:, 5], 4).tolist(), 'ins': np.round(rows[:, 3], 4).tolist(),
                 'b64': base64.b64encode(p8.tobytes()).decode()},
        'space': {'n': int(f8.shape[0]), 'w': int(f8.shape[1]), 'RH': float(S['RH']), 'R0': float(S['R0']),
                  'tick': srow[:, 0].astype(int).tolist(), 'mid': np.round(srow[:, 1], 2).tolist(), 'ins': np.round(srow[:, 4], 4).tolist(),
                  'b64': base64.b64encode(f8.tobytes()).decode()}}
H = np.load('sims/run1235/shell_heavy.npz'); hf = H['frames']; hr = H['rows']
e8 = np.clip(np.sqrt(hf[:, 0] / hf[:, 0].max()) * 255, 0, 255).astype(np.uint8); fmax = float(np.abs(hf[:, 1]).max())
w8 = np.clip(hf[:, 1] / fmax * 127 + 128, 0, 255).astype(np.uint8)
data['shell'] = {'n': int(e8.shape[0]), 'w': int(e8.shape[1]), 'dx': 3.0, 'RH': float(H['RH']), 'R0': float(H['R0']), 'fmax': fmax,
                 'tick': hr[:, 0].astype(int).tolist(), 'mid': np.round(hr[:, 1], 1).tolist(), 'ins': np.round(hr[:, 3], 4).tolist(),
                 'wr': np.round(hr[:, 5] / hr[0, 5], 4).tolist(), 'hz': hr[:, 7].tolist(),
                 'b64': base64.b64encode(e8.tobytes()).decode(), 'f64': base64.b64encode(w8.tobytes()).decode()}
Q = np.load('sims/run1236/fall_m0.02.npz'); qp = Q['prof'][:, :451]; qr = Q['rows']
q8 = np.clip(np.sqrt(qp / qp.max()) * 255, 0, 255).astype(np.uint8)
data['ruler'] = {'n': int(q8.shape[0]), 'w': int(q8.shape[1]), 'dx': 2.0, 'RH': float(Q['RH']), 'R0': float(Q['R0']), 'mark': float(Q['RH']) + 16.0, 'markLabel': 'by hand: turned back',
                 'tick': qr[:, 0].astype(int).tolist(), 'mid': np.round(qr[:, 1], 2).tolist(), 'wr': np.round(qr[:, 5], 4).tolist(), 'ins': np.round(qr[:, 3], 4).tolist(),
                 'b64': base64.b64encode(q8.tobytes()).decode()}
H = np.load('sims/run1237/shell_heavy.npz'); hf = H['frames']; hr = H['rows']
e8 = np.clip(np.sqrt(hf[:, 0] / hf[:, 0].max()) * 255, 0, 255).astype(np.uint8); fmax = float(np.abs(hf[:, 1]).max())
w8 = np.clip(hf[:, 1] / fmax * 127 + 128, 0, 255).astype(np.uint8)
data['both'] = {'n': int(e8.shape[0]), 'w': int(e8.shape[1]), 'dx': 3.0, 'RH': float(H['RH']), 'R0': float(H['R0']), 'fmax': fmax,
                'tick': hr[:, 0].astype(int).tolist(), 'mid': np.round(hr[:, 1], 1).tolist(), 'ins': np.round(hr[:, 3], 4).tolist(),
                'wr': np.round(hr[:, 5] / 60.0, 4).tolist(), 'hz': hr[:, 7].tolist(),
                'b64': base64.b64encode(e8.tobytes()).decode(), 'f64': base64.b64encode(w8.tobytes()).decode()}
data['line']['mark'] = data['line']['RH'] ** 2 / data['line']['R0']; data['line']['markLabel'] = 'mirror point'
K = np.load('sims/run1247/frames.npz')
data['wall'] = {'n': int(K['inc'].shape[1]), 'w': int(K['inc'].shape[2]), 'A': int(K['A']), 'B': int(K['B']), 'W': int(K['W']), 'names': [str(a) for a in K['names']],
                'tick': K['tick'].tolist(), 'count': np.round(K['count'], 5).tolist(), 'back': np.round(K['back'], 5).tolist(), 'v': np.round(K['v'], 4).tolist(),
                'law': np.round(K['law'], 4).tolist(), 'avg': np.round(K['avg'], 4).tolist(), 'mirror': [bool(a) for a in K['mk']],
                'b64': base64.b64encode(K['inc'].tobytes()).decode(), 'r64': base64.b64encode(K['ret'].tobytes()).decode()}

# ---- scene 7: light falling at one body (run 1249, WAL-140). Run 1249's own profile and step, imported from its run.py.
import importlib.util
_sp = importlib.util.spec_from_file_location('run1249', 'sims/run1249/run.py'); R9 = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(R9)
RHf, SIG = 25, 16.0; RC = 40 * RHf + 6 * SIG + 20; RDET = 260.0 + 4 * SIG; KS = [0.3, 0.1, 0.01]; NF = 150; VIEW = int(RDET + 30); T0 = int(RC - RDET - 50) // 2 * 2
# Launched where the line is free (run 1249's taper: u = 0 from 40 RH), so the packet is purely inward; recording starts when it nears the view.
def fall_run(k0, T):
    r, u, N, Lr = R9.profile_line(RHf, False, length=(RC + T0 + T + 400) / RHf); n = len(r)
    A, B = R9.light_packet(r, RC, SIG, -k0, 'A'); cs = R9.coins(N, Lr, 0.0); i_det = int(np.searchsorted(r, RDET)); nv = int(np.searchsorted(r, VIEW))
    sl = N / Lr; fr = []; tot = []; cum = []; tk = []; flux = 0.0; stride = max(1, T // NF); out_top = []
    for t in range(T0 + T + 1):
        if t >= T0 and (t - T0) % stride == 0 and len(fr) < NF:
            e = abs(A) ** 2 + abs(B) ** 2; fr.append(e[:nv].copy()); tot.append(float(e.sum())); cum.append(flux); tk.append(t - T0); out_top.append(float(e[int(np.searchsorted(r, 260.0)):nv].sum()))
        flux += abs(B[i_det]) ** 2 - abs(A[i_det]) ** 2; A, B = R9.tick(A, B, cs[t % 2])
    e = abs(A) ** 2 + abs(B) ** 2; cum = np.array(cum); back = cum - np.minimum.accumulate(np.minimum(cum, 0))
    return dict(r=r[:nv], sl=sl[:nv], fr=np.array(fr), tot=tot, back=back, tick=tk, flux_end=float(back[-1]), out_top=out_top, ends=(float(e[:10].sum()), float(e[-10:].sum())), full=float(e.sum()))
def t_back(k0):
    r, u, N, Lr = R9.profile_line(RHf, False, length=(RC + 8000 + 400) / RHf); A, B = R9.light_packet(r, RC, SIG, -k0, 'A'); cs = R9.coins(N, Lr, 0.0); i_det = int(np.searchsorted(r, RDET)); fl = 0.0; lo = 0.0
    for t in range(8000):
        fl += abs(B[i_det]) ** 2 - abs(A[i_det]) ** 2; lo = min(lo, fl); A, B = R9.tick(A, B, cs[t % 2])
        if fl - lo > 0.999: return t - T0
    return 8000
TT = int(1.05 * max(t_back(k) for k in KS)); TT -= TT % NF; FR = [fall_run(k, TT) for k in KS]
fm = [f['fr'].max() for f in FR]
data['fall'] = {'n': NF, 'w': int(FR[0]['fr'].shape[1]), 'RH': RHf, 'R0': RC, 'rdet': RDET, 'ks': KS, 'tick': FR[0]['tick'], 'prof': np.round(FR[0]['sl'], 4).tolist(),
    'turn': [float(np.interp(abs(np.sin(k)), FR[0]['sl'], FR[0]['r'])) for k in KS],
    'share': [np.round(f['tot'], 9).tolist() for f in FR], 'back': [np.round(f['back'], 5).tolist() for f in FR],
    'b64': base64.b64encode(b''.join(np.clip(np.sqrt(f['fr'] / m) * 255, 0, 255).astype(np.uint8).tobytes() for f, m in zip(FR, fm))).decode()}
for k, f in zip(KS, FR):
    print('fall k=%.2f total min %.12f max %.12f; back %.5f; outer ten links: horizon end %.2e, far end %.2e; turn at r=%.1f' % (k, min(f['tot']), max(f['tot']), f['flux_end'], f['ends'][0], f['ends'][1], data['fall']['turn'][KS.index(k)]))
for k, f in zip(KS, FR):
    print('fall k=%.2f sent back at frames 0,10,30,60,100,149:' % k, [round(float(f['back'][j]), 4) for j in (0, 10, 30, 60, 100, 149)], 'max squares at r>260 in first 20 frames %.2e' % max(f['out_top'][:20]))
print('fall frames', NF, 'ticks', TT, 'width', data['fall']['w'])
html = open('sims/run1234/movie_template.html').read().replace('/*DATA*/', json.dumps(data))
open('sims/run1234/movie.html', 'w').write(html); open('movie.html', 'w').write(html); print('movie.html', len(html) // 1024, 'KB')
