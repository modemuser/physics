// Verifies the page's own script (its pure functions and its data) against results.json, in node, no browser.
const fs = require("fs"), path = require("path");
const root = path.resolve(__dirname, "..", "..");
const html = fs.readFileSync(path.join(root, "tower.html"), "utf8");
const D = JSON.parse(html.match(/<script id="data" type="application\/json">([\s\S]*?)<\/script>/)[1]);
const pure = html.split("//PURE-BEGIN")[1].split("//PURE-END")[0];
const P = new Function("D", pure + "; return {frac,pairR,moveCounts,sigma3,rootsAt,runOf,shares,dayTick,seqRoots};")(D);
const r46 = JSON.parse(fs.readFileSync(path.join(root, "sims/run1346/results.json"), "utf8"));
const cells = r46.counts_by_norm_level_frame;
let n = 0; const ok = (c, w) => { if (!c) { console.error("FAILED: " + w); process.exit(1); } n++; };
// 1. the frame-move counts for each of the 240 roots, in the page's own code
const want = JSON.stringify({"-2":1,"-1":56,"0":126,"1":56,"2":1});
const sorted = o => JSON.stringify(Object.fromEntries(Object.keys(o).sort((a,b)=>a-b).map(k=>[k,o[k]])));
for (let i = 0; i < 240; i++) ok(sorted(P.moveCounts(D, i)) === sorted(JSON.parse(want)), "move counts for root " + i);
// 2. the web table against run 1346's cells, from the page's formula and from the page's data
for (let l = 0; l < 4; l++) for (let a = -2; a <= 2; a++) {
  ok(P.rootsAt(l, a) === cells["2|l" + l + "|a" + a], "formula cell " + l + "," + a);
  ok(D.web.table[l][a + 2] === cells["2|l" + l + "|a" + a], "data cell " + l + "," + a);
}
// 3. shares: alpha + omega = 1, 4 alpha omega = 1 - mean^2, as strings, every run of 1..24 ticks
for (let m = 1; m <= 24; m++) for (let k = 0; k <= m; k++) { const s = P.shares(k, m); ok(s.sum === "1" && s.four === s.onemean, "shares " + k + "/" + m); }
const s23 = P.shares(2, 3); ok(s23.omega === "2/3" && s23.alpha === "1/3" && s23.product === "2/9", "run of three");
// 4. the balls carried by the page
const b = r46.balls.from_frame0;
ok(JSON.stringify(D.web.balls.E9) === JSON.stringify(b.E9) && JSON.stringify(D.web.balls.E10) === JSON.stringify(b.E10) && D.web.balls.E8.every(v => v === 240), "balls");
// 5. a root's own shift and the straight: the pairing of a root with itself is 2, with its negative -2
ok(P.pairR(D, D.roots[5], D.roots[5]) === 2, "pairing of a root with itself");
// 6. days and ticks, for the three day lengths
for (const d of [6, 24, 30]) for (let t = 0; t < 300; t++) { const [q, r] = P.dayTick(d, t); ok(q * d + r === t && r < d, "day/tick"); }
// 7. the fixed-seed sequence is reproducible and in range
const s1 = P.seqRoots(400), s2 = P.seqRoots(400); ok(JSON.stringify(s1) === JSON.stringify(s2) && s1.every(v => v >= 0 && v < 240), "seq");
console.log(JSON.stringify({checks_passed: n, note: "page script's pure functions and data run in node against sims/run1346/results.json"}));
