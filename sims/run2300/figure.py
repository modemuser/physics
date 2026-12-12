"""Run 2300's figure: the four masses (old labels) against the observer's depth, log scale; writes figure.html."""
import json, math
d = json.load(open('sims/run2300/sweep.json')); ys = d['y']; S = d['old']
W, H, l, r, t, b = 400, 300, 44, 86, 46, 34
x = lambda y: l + (W - l - r) * y / 8
lo, hi = -6, 2
yv = lambda m: t + (H - t - b) * (hi - math.log10(max(m, 10 ** lo))) / (hi - lo)
cols = ['#257de0', '#f47230', '#00b894', '#f2a600'][::-1]
names = ['heaviest', 'second', 'third', 'light']
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" font-family="system-ui,sans-serif">',
       f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
       '<text x="12" y="18" font-size="13" font-weight="600" fill="#1f1f1f">Masses against the observer\'s depth</text>',
       '<text x="12" y="34" font-size="10.5" fill="#6b6b6b">old labels, electron copies; depth y = Mercator row, tanh y = u</text>']
for e in range(lo, hi + 1, 2):
    svg.append(f'<line x1="{l}" x2="{W - r}" y1="{yv(10**e):.1f}" y2="{yv(10**e):.1f}" stroke="#e6e6e6"/>'
               f'<text x="{l - 5}" y="{yv(10**e) + 3:.1f}" font-size="10" text-anchor="end" fill="#6b6b6b">1e{e}</text>')
for k in range(0, 9, 2):
    svg.append(f'<text x="{x(k):.1f}" y="{H - b + 14}" font-size="10" text-anchor="middle" fill="#6b6b6b">{k}</text>')
svg.append(f'<text x="{(l + W - r) / 2:.1f}" y="{H - 6}" font-size="10" text-anchor="middle" fill="#6b6b6b">depth y</text>')
for tag, yy in (('thirds', math.log(2) / 2), ('y=3.54', 3.54), ('y=4.94', 4.94)):
    svg.append(f'<line x1="{x(yy):.1f}" x2="{x(yy):.1f}" y1="{t}" y2="{H - b}" stroke="#9c9c9c" stroke-dasharray="3 3"/>'
               f'<text x="{x(yy) + 3:.1f}" y="{t + 9}" font-size="9" fill="#6b6b6b">{tag}</text>')
for j in range(4):
    pts = ' '.join(f'{x(y):.1f},{yv(S[i][j]):.1f}' for i, y in enumerate(ys))
    svg.append(f'<polyline points="{pts}" fill="none" stroke="{cols[j]}" stroke-width="2"/>')
    ylab = yv(S[-1][j]) + {0: -3, 1: 9, 2: 13, 3: 4}[3 - j if False else (0 if names[j] == 'heaviest' else 1 if names[j] == 'second' else 2 if names[j] == 'third' else 3)]
    svg.append(f'<text x="{W - r + 4}" y="{ylab:.1f}" font-size="10" fill="#1f1f1f">{names[j]}</text>')
svg.append(f'<text x="{l + 4}" y="{H - b - 6}" font-size="9" fill="#6b6b6b">light = (11&#8730;10/5) sech&#178;y; dashed: thirds, ratio 207, ratio 3477</text>')
svg.append('</svg>')
open('sims/run2300/figure.html', 'w').write('<!DOCTYPE html><html><body style="margin:0">' + '\n'.join(svg) + '</body></html>')
