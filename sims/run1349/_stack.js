// ================= E0 and E1: a run of ticks
var runk = document.getElementById("runk"), runn = document.getElementById("runn");
function drawRun(){
  var n = +runn.value; runk.max = n; if(+runk.value > n) runk.value = n;
  var k = +runk.value;
  document.getElementById("runkv").textContent = k + " of " + n;
  var run = runOf(k,n), box = document.getElementById("runstrip"); box.textContent = "";
  box.style.gridTemplateColumns = "repeat(" + (n === 12 ? 6 : n) + ",minmax(0,1fr))";
  run.forEach(function(b){ box.appendChild(el("div","tk " + (b ? "r" : "m"), b ? "+χ" : "−χ")); });
  var sh = shares(k,n), T = document.getElementById("e01t"); T.textContent = "";
  rowTd(T, "α: share showing the opposite", sh.alpha);
  rowTd(T, "ω: share showing the χ", sh.omega);
  rowTd(T, "α + ω", sh.sum, "proven for every run");
  rowTd(T, "mean of the first ceiling", sh.mean, "= ω − α, proven");
  rowTd(T, "4 α ω", sh.four);
  rowTd(T, "1 − mean²", sh.onemean, "equal, proven");
  rowTd(T, "α ω", sh.product);
}
runk.addEventListener("input", drawRun);
runn.addEventListener("change", function(){ var n = +runn.value; runk.value = Math.round(2*n/3); drawRun(); });

// ================= E9: the stack
var TOPI = rootIndex(dbl(D.theta)), SEQ = seqRoots(400);
var S = {tr: D.electron, sh: TOPI, mode: "same", clk: "dot", t: 0, d: 24, fr: [0], timer: null};
var COLS = {"2":"dm2","1":"dm1","0":"dm0","-1":"dn1","-2":"dn2"};
function shiftIdx(day){ return S.mode === "seq" ? SEQ[day % SEQ.length] : S.sh; }
function gOf(day){ return pairR(D, D.roots[S.tr], D.roots[shiftIdx(day)]); }
function frameAt(day){ while(S.fr.length <= day) S.fr.push(S.fr[S.fr.length-1] + gOf(S.fr.length-1)); return S.fr[day]; }
function resetStack(){ sStop(); S.t = 0; S.fr = [0]; renderStack(); }
var sroof = document.getElementById("sroof"), sworld = sv("g",{}); sroof.appendChild(sworld);
Object.keys(radii).forEach(function(k){ sworld.appendChild(sv("circle",{cx:0,cy:0,r:radii[k],"class":"ring"})); });
var sdots = D.roots.map(function(r,i){
  var p = proj(dbl(r)), c = sv("circle",{cx:p[0].toFixed(5),cy:p[1].toFixed(5),r:0.016,"class":"dm0",style:"cursor:pointer"});
  c.addEventListener("click", function(){
    if(S.clk === "dot"){ S.tr = i; } else { S.sh = i; S.mode = "same"; document.getElementById("shMode").value = "same"; document.getElementById("shNum").value = i; }
    resetStack();
  });
  sworld.appendChild(c); return c;
});
var shHalo = sv("circle",{r:0.05,fill:"none","stroke-width":0.012,"stroke-dasharray":"0.03 0.02",style:"stroke:var(--ink)"});
var trHalo = sv("circle",{r:0.055,"class":"halo"}), trDot = sv("circle",{r:0.03,"class":"pick"});
sworld.appendChild(shHalo); sworld.appendChild(trHalo); sworld.appendChild(trDot);
function sStop(){ if(S.timer){ clearInterval(S.timer); S.timer = null; } document.getElementById("sPlay").textContent = "play"; }
function sAdv(k){ S.t += k; renderStack(); }
document.getElementById("sTick").addEventListener("click", function(){ sStop(); sAdv(1); });
document.getElementById("sDay").addEventListener("click", function(){ sStop(); sAdv(S.d); });
document.getElementById("sPlay").addEventListener("click", function(){
  if(S.timer){ sStop(); return; }
  S.timer = setInterval(function(){ sAdv(S.d); }, 650); this.textContent = "pause";
});
document.getElementById("sReset").addEventListener("click", resetStack);
document.getElementById("dlen").addEventListener("change", function(){ S.d = +this.value; resetStack(); });
document.getElementById("shTop").addEventListener("click", function(){ S.sh = TOPI; S.mode = "same"; document.getElementById("shMode").value = "same"; document.getElementById("shNum").value = TOPI; resetStack(); });
document.getElementById("shDot").addEventListener("click", function(){ S.sh = S.tr; S.mode = "same"; document.getElementById("shMode").value = "same"; document.getElementById("shNum").value = S.tr; resetStack(); });
document.getElementById("shGo").addEventListener("click", function(){ var i = Math.max(0, Math.min(239, parseInt(document.getElementById("shNum").value,10) || 0)); S.sh = i; S.mode = "same"; document.getElementById("shMode").value = "same"; resetStack(); });
document.getElementById("shMode").addEventListener("change", function(){ S.mode = this.value; resetStack(); });
function setClk(w){ S.clk = w; document.getElementById("clkDot").className = w === "dot" ? "on" : ""; document.getElementById("clkSh").className = w === "sh" ? "on" : ""; }
document.getElementById("clkDot").addEventListener("click", function(){ setClk("dot"); });
document.getElementById("clkSh").addEventListener("click", function(){ setClk("sh"); });

function miniSvg(dotsToo){
  var m = sv("svg",{viewBox:"-1.12 -1.12 2.24 2.24"});
  if(dotsToo) D.roots.forEach(function(r){ var p = proj(dbl(r)); m.appendChild(sv("circle",{cx:p[0].toFixed(4),cy:p[1].toFixed(4),r:0.03,"class":"dm0"})); });
  else Object.keys(radii).forEach(function(k){ m.appendChild(sv("circle",{cx:0,cy:0,r:radii[k],"class":"ring","style":"stroke-width:0.012"})); });
  return m;
}
function sgn(g){ return g > 0 ? "up " + g : g < 0 ? "down " + (-g) : "stays"; }
function renderStack(){
  var day = Math.floor(S.t / S.d), tick = S.t % S.d, n = frameAt(day), si = shiftIdx(day), g = gOf(day);
  var mc = moveCounts(D, si);
  // big picture
  D.roots.forEach(function(r,i){ var m = pairR(D, D.roots[i], D.roots[si]); sdots[i].setAttribute("class", COLS[String(m)]); sdots[i].setAttribute("r", Math.abs(m) === 2 ? 0.03 : 0.017); });
  var p = proj(dbl(D.roots[S.tr])), q = proj(dbl(D.roots[si]));
  trDot.setAttribute("cx",p[0]); trDot.setAttribute("cy",p[1]); trHalo.setAttribute("cx",p[0]); trHalo.setAttribute("cy",p[1]);
  shHalo.setAttribute("cx",q[0]); shHalo.setAttribute("cy",q[1]);
  var lg = document.getElementById("slegend"); lg.textContent = "";
  [["2","up two frames"],["1","up one"],["0","stay"],["-1","down one"],["-2","down two"]].forEach(function(x){
    var sp = el("span"); var sw = sv("svg",{viewBox:"0 0 10 10",width:11,height:11,style:"display:inline-block;width:11px;height:11px;vertical-align:-1px;margin-right:5px"}); sw.appendChild(sv("circle",{cx:5,cy:5,r:5,"class":COLS[x[0]]}));
    sp.appendChild(sw); sp.appendChild(document.createTextNode(x[1] + " (" + mc[x[0]] + ")")); lg.appendChild(sp);
  });
  var sp2 = el("span"); sp2.textContent = "ringed dashed: the day's shift root; red: the dot followed"; lg.appendChild(sp2);
  // info
  var T = document.getElementById("sinfo"); T.textContent = "";
  rowTd(T, "the dot followed", "root " + S.tr + ": " + shortLabel(dbl(D.roots[S.tr])));
  rowTd(T, "the day's shift root", "root " + si + ": " + shortLabel(dbl(D.roots[si])) + (si === TOPI ? " (the top root)" : ""), "put in");
  rowTd(T, "it moves this dot", sgn(g) + (Math.abs(g) === 1 ? " frame" : g === 0 ? "" : " frames") + " a day", "pairing " + g);
  rowTd(T, "all 240 under this shift", mc["2"] + " up two, " + mc["1"] + " up one, " + mc["0"] + " stay, " + mc["-1"] + " down one, " + mc["-2"] + " down two");
  rowTd(T, "machine tick t", S.t + " = day " + day + ", tick " + tick + " of " + S.d);
  rowTd(T, "the dot is now (α, n)", "n = " + n + " (the frame number)");
  // coil and straight
  var cs = document.getElementById("coil"); cs.textContent = "";
  var d = S.d;
  for(var i = 0; i < d; i++){
    var a = 2*Math.PI*i/d - Math.PI/2;
    cs.appendChild(sv("circle",{cx:(60 + 44*Math.cos(a)).toFixed(2),cy:(60 + 44*Math.sin(a)).toFixed(2),r:i === tick ? 5 : 2.6,"class":i === tick ? "pick" : "d"}));
  }
  var tx = sv("text",{x:60,y:64,"text-anchor":"middle","font-size":13,fill:"currentColor"}); tx.textContent = tick; cs.appendChild(tx);
  var X0 = 135, X1 = 330, Y0 = 108, Y1 = 12, days = Math.max(day, 6), lo = 0, hi = 0, k;
  for(k = 0; k <= day; k++){ lo = Math.min(lo, frameAt(k)); hi = Math.max(hi, frameAt(k)); }
  if(hi - lo < 4){ hi = lo + 4; }
  function X(dd){ return X0 + (X1 - X0) * dd / days; }
  function Y(v){ return Y0 + (Y1 - Y0) * (v - lo) / (hi - lo); }
  cs.appendChild(sv("line",{x1:X0,y1:Y(0),x2:X1,y2:Y(0),"class":"axis"}));
  cs.appendChild(sv("line",{x1:X0,y1:Y0,x2:X0,y2:Y1,"class":"axis"}));
  var pts = []; for(k = 0; k <= day; k++) pts.push(X(k).toFixed(1) + "," + Y(frameAt(k)).toFixed(1));
  cs.appendChild(sv("polyline",{points:pts.join(" "),"class":"cl",style:"stroke:var(--pick)"}));
  cs.appendChild(sv("circle",{cx:X(day),cy:Y(n),r:3.5,"class":"pick"}));
  var lb = sv("text",{x:X1,y:Y1 - 1,"text-anchor":"end","font-size":10,fill:"currentColor"}); lb.textContent = "frame " + n + " on day " + day; cs.appendChild(lb);
  // seven frames
  var m7 = document.getElementById("mini7"); m7.textContent = "";
  for(var f = n - 3; f <= n + 3; f++){
    var box = el("div","mini" + (f === n ? " now" : "")), ms = miniSvg(true);
    ms.appendChild(sv("circle",{cx:p[0],cy:p[1],r:f === n ? 0.085 : 0.075,"class":f === n ? "pick" : "","fill":f === n ? "" : "none","stroke":"var(--pick)","stroke-width":0.02,opacity:f === n ? 1 : 0.5}));
    box.appendChild(ms); box.appendChild(el("div","cap",(f === n ? "now " : "") + "frame " + f)); m7.appendChild(box);
  }
  // slideshow
  var st = document.getElementById("sstrip"); st.textContent = "";
  for(var dd = Math.max(0, day - 7); dd <= day; dd++){
    var fr = el("div","frame" + (dd === day ? " now" : "")), ss = miniSvg(false);
    ss.appendChild(sv("circle",{cx:p[0],cy:p[1],r:0.09,"class":"pick"}));
    fr.appendChild(ss); var cap = el("div","cap"); cap.appendChild(el("b","","day " + dd)); cap.appendChild(el("br")); cap.appendChild(document.createTextNode("frame " + frameAt(dd))); fr.appendChild(cap); st.appendChild(fr);
  }
}

// ================= E10: the web
function fmt(x){ return String(x).replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
(function(){
  var T = document.getElementById("webt"), hr = el("tr"), a, l;
  hr.appendChild(el("th","","level ↓  frame →"));
  for(a = -2; a <= 2; a++) hr.appendChild(el("th","",String(a)));
  T.appendChild(hr);
  for(l = 0; l <= 3; l++){
    var tr = el("tr"); tr.appendChild(el("th","","level " + l + (l === 0 ? " (E9)" : "")));
    for(a = -2; a <= 2; a++){ var v = D.web.table[l][a + 2]; tr.appendChild(el("td", (l === 0 ? "e8 " : "") + (v === 0 ? "z" : ""), fmt(v))); }
    T.appendChild(tr);
  }
  var cv = document.getElementById("curves");
  function curve(title, data, kind, color, note){
    var box = el("div","curve"); box.appendChild(el("div","small",title));
    var W = 200, H = 110, x0 = 30, x1 = 190, y0 = 96, y1 = 10, s = sv("svg",{viewBox:"0 0 " + W + " " + H,role:"img","aria-label":title});
    s.appendChild(sv("line",{x1:x0,y1:y0,x2:x1,y2:y0,"class":"axis"})); s.appendChild(sv("line",{x1:x0,y1:y0,x2:x0,y2:y1,"class":"axis"}));
    var K = data.length - 1, lo, hi, ty;
    if(kind === "flat"){ lo = 0; hi = 300; ty = function(v){ return v; }; }
    else if(kind === "lin"){ lo = 0; hi = 2400; ty = function(v){ return v; }; }
    else { lo = Math.log10(100); hi = Math.log10(1e7); ty = function(v){ return Math.log10(v); }; }
    var pts = data.map(function(v,k){ return (x0 + (x1 - x0) * k / K).toFixed(1) + "," + (y0 + (y1 - y0) * (ty(v) - lo) / (hi - lo)).toFixed(1); });
    s.appendChild(sv("polyline",{points:pts.join(" "),"class":"cl",style:"stroke:" + color}));
    var t1 = sv("text",{x:x1,y:106,"text-anchor":"end","font-size":9,fill:"currentColor"}); t1.textContent = "k = " + K; s.appendChild(t1);
    var t2 = sv("text",{x:x0 + 3,y:y1 + 4,"font-size":9,fill:"currentColor"}); t2.textContent = kind === "flat" ? "240" : kind === "lin" ? "2,400 (axis)" : "10 million (log axis)"; s.appendChild(t2);
    var t3 = sv("text",{x:x1,y:y0 - 4 - (y0 - y1) * (ty(data[K]) - lo) / (hi - lo),"text-anchor":"end","font-size":9,fill:"currentColor"}); t3.textContent = fmt(data[K]); s.appendChild(t3);
    box.appendChild(s); box.appendChild(el("div","small soft",note)); cv.appendChild(box);
  }
  curve("E8: stops", D.web.balls.E8, "flat", "var(--bar)", "240 at every number of steps k.");
  curve("E9: adds", D.web.balls.E9, "lin", "var(--six)", "A line: about 16 more roots a step.");
  curve("E10: multiplies", D.web.balls.E10, "log", "var(--pick)", "A straight rise on a log axis: each step multiplies.");
  document.getElementById("growthnote").textContent = D.web.growth_note;
})();

drawRun();
shHalo.setAttribute("r", 0.05);
renderStack();
window.STACK = {D:D, S:S, renderStack:renderStack, drawRun:drawRun, resetStack:resetStack};
