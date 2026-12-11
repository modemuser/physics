import numpy as np, zlib, struct, base64, json
F=np.load('frames.npz')
def png(arr,path):
    h,w,_=arr.shape; raw=b''.join(b'\x00'+arr[i].tobytes() for i in range(h))
    def ch(t,d): c=struct.pack('>I',len(d))+t+d; return c+struct.pack('>I',zlib.crc32(t+d)&0xffffffff)
    open(path,'wb').write(b'\x89PNG\r\n\x1a\n'+ch(b'IHDR',struct.pack('>IIBBBBB',w,h,8,2,0,0,0))+ch(b'IDAT',zlib.compress(raw,9))+ch(b'IEND',b''))
def cmap(x):   # x in 0..1 -> rgb (black-purple-orange-yellow)
    x=np.clip(x,0,1)
    r=np.clip(1.5*x*1.0,0,1); g=np.clip(1.6*x-0.45,0,1); b=np.clip(np.where(x<.5,2*x,1.4-1.4*x)*0.9,0,1)
    return (np.stack([r,g,b],-1)*255).astype(np.uint8)
def montage(key,path,scale=3):
    out=[]
    for kind in ('slice','proj'):
        A=F[f'{key}_{kind}']; idx=np.linspace(0,len(A)-1,4).astype(int); mx=A.max()
        panels=[np.kron(cmap((A[i]/mx)**0.5),np.ones((scale,scale,1),np.uint8)) for i in idx]
        pad=np.full((panels[0].shape[0],4,3),255,np.uint8)
        row=np.concatenate(sum([[p,pad] for p in panels],[])[:-1],axis=1); out.append(row)
    sep=np.full((4,out[0].shape[1],3),255,np.uint8)
    png(np.concatenate([out[0],sep,out[1]],0),path)
    return F[f'{key}_times'][idx].tolist()
tl={}
tl['slow']=montage('diag_m0.3_f0.1','frames_slow_diag_m0.3.png')
tl['fast']=montage('diag_m0.3_f0.9','frames_fast_diag_m0.3.png')
# html
res=json.load(open('results_cases.json'))
cases=[]
for key in ('generic_m0.3_f0.1','generic_m0.3_f0.5','generic_m0.3_f0.9'):
    A=F[f'{key}_proj']; mx=A.max(); u8=np.round(255*(A/mx)**0.5).astype(np.uint8)
    t=F[f'{key}_times'].tolist()
    d,m,f=key.split('_'); r=[c for c in res if c['dir']==d and c['m']==float(m[1:]) and abs(c['f_nominal']-float(f[1:]))<1e-9][0]
    cases.append(dict(name=f"m = {r['m']}, speed {r['speed_pred_avg']:.2f} c (k0 group speed {r['f_target']:.2f} c), generic direction",N=96,n=len(u8),times=t,
       data=base64.b64encode(u8.tobytes()).decode(),info=f"packet-mean speed {r['speed_pred_avg']:.3f} grid/tick = {r['speed_pred_avg']/2:.3f} cube sides/tick; measured {r['speed_meas']:.3f}; width {r['sigpar_t0']:.1f} to {r['sigpar_T']:.1f} grid; left-hand share {r['fL_t0']:.3f}"))
html="""<!doctype html><meta charset=utf-8><title>run 1803: a massive walker moving in 3D</title>
<style>body{font:15px/1.4 system-ui,sans-serif;background:#111;color:#ddd;margin:16px;max-width:760px}canvas{width:480px;height:480px;image-rendering:pixelated;background:#000;border:1px solid #444}button{margin:2px;padding:4px 8px}#i{color:#9ab}</style>
<h3>A massive walker with both hands, moving in three dimensions</h3>
<p>Projected density (sum along z) of a Gaussian packet of the 16-component pair step (left walker V*, right walker its mirror, joined by the mass m). Exact evolution in momentum space. No E8 label on the particle. Local file, not published.</p>
<div id=b></div><canvas id=c width=96 height=96></canvas><br>
<button id=p>pause</button> tick <input type=range id=s min=0 max=59 value=0 style="width:300px"> <span id=t></span>
<p id=i></p><p>Horizontal axis x, vertical y (grid units; one cube side = 2 grid units). Brightness is the square root of the density.</p>
<script>
const CASES=__CASES__;
let cur=0,fr=0,play=true;const cv=document.getElementById('c'),cx=cv.getContext('2d'),im=cx.createImageData(96,96);
const dec=CASES.map(c=>Uint8Array.from(atob(c.data),ch=>ch.charCodeAt(0)));
function col(x){x/=255;const r=Math.min(1,1.5*x),g=Math.min(1,Math.max(0,1.6*x-.45)),b=Math.max(0,Math.min(1,(x<.5?2*x:1.4-1.4*x)*.9));return[r*255,g*255,b*255]}
const LUT=Array.from({length:256},(_,i)=>col(i));
function draw(){const c=CASES[cur],d=dec[cur],o=fr*96*96;for(let x=0;x<96;x++)for(let y=0;y<96;y++){const v=d[o+x*96+y],p=(y*96+x)*4,l=LUT[v];im.data[p]=l[0];im.data[p+1]=l[1];im.data[p+2]=l[2];im.data[p+3]=255}
cx.putImageData(im,0,0);document.getElementById('t').textContent=c.times[fr];document.getElementById('s').value=fr;document.getElementById('i').textContent=c.name+': '+c.info}
const bd=document.getElementById('b');CASES.forEach((c,i)=>{const b=document.createElement('button');b.textContent=c.name;b.onclick=()=>{cur=i;fr=0;draw()};bd.appendChild(b)});
document.getElementById('p').onclick=e=>{play=!play;e.target.textContent=play?'pause':'play'};
document.getElementById('s').oninput=e=>{fr=+e.target.value;draw()};
setInterval(()=>{if(play){fr=(fr+1)%CASES[cur].n;draw()}},80);draw();
</script>"""
open('electron.html','w').write(html.replace('__CASES__',json.dumps(cases)))
import os;print(os.path.getsize('electron.html'),tl)
