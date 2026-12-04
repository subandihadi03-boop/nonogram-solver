import fs from 'node:fs';
const [I = '/input', O = '/output'] = process.argv.slice(2), ids = fs.readdirSync(I).sort(), B = +process.env.B || 1.9e9;
let work = 0, lim = 0;
// CDCL over an order encoding of each line; decisions follow loopy-BP beliefs (weighted placement DP per line),
// refreshed every few conflicts; epochs restart BP with other parameters to escape heavy-tailed runs
const solve = function* (id) {
  let w = 0, h = 0, n = 0, vl = new Int8Array(9), ok = 0;
  try {
    const a = fs.readFileSync(I + '/' + id + '/puzzle.txt', 'utf8').split('\n').map(l => l.trim()), nums = l => l.split(/\s+/).map(Number).filter(x => x > 0);
    while (!a[0]) a.shift();
    [w, h] = nums(a.shift());
    while (a.length && !a.at(-1)) a.pop();
    const C = (a.length > w + h ? a.filter(x => x) : a).map(nums), cls = [];
    n = w * h;
    // lit = 2*var + neg; var 0 is constant true, vars 1..n are cells; S(j,p) = "block j starts at >= p"
    let nv = n + 1;
    const A = (...l) => { const c = []; for (const x of l) { if (!x) return; x > 1 && !c.includes(x) && c.push(x) } cls.push(c) };
    const X = Array.from({ length: h + w }, (_, L) => L < h ? Array.from({ length: w }, (_, x) => L * w + x) : Array.from({ length: h }, (_, y) => y * w + L - h));
    for (let L = 0; L < h + w; L++) {
      const c = C[L] || [], k = c.length, N = X[L].length, cell = x => 2 * X[L][x] + 2, lo = [], hi = [], bs = [];
      for (let j = 0, s = 0; j < k; j++) lo[j] = s, s += c[j] + 1;
      for (let j = k, s = -1; j--;) s += c[j] + 1, hi[j] = N - s;
      for (let j = 0; j < k; j++) bs[j] = nv - lo[j] - 1, nv += hi[j] - lo[j];
      const V = (j, p) => p <= lo[j] ? 0 : p > hi[j] ? 1 : 2 * (bs[j] + p);
      for (let j = 0; j < k; j++) for (let p = lo[j] + 1; p <= hi[j]; p++) A(V(j, p + 1) ^ 1, V(j, p)), j < k - 1 && A(V(j, p) ^ 1, V(j + 1, p + c[j] + 1));
      for (let x = 0; x < N; x++) {
        for (let j = 0; j < k; j++) A(V(j, x - c[j] + 1) ^ 1, V(j, x + 1), cell(x));
        for (let q = 0; q <= k; q++) A(q ? V(q - 1, x - c[q - 1] + 1) : 1, q < k ? V(q, x + 1) ^ 1 : 1, cell(x) ^ 1);
      }
    }
    vl = new Int8Array(2 * nv);
    const lev = new Int32Array(nv), rsn = [], W = Array.from({ length: 2 * nv }, () => []), seen = new Uint8Array(nv), ls = new Int32Array(nv), tr = [], tl = [];
    const asg = (l, r) => { vl[l] = 1; vl[l ^ 1] = -1; lev[l >> 1] = tl.length; rsn[l >> 1] = r; tr.push(l) };
    const att = c => { W[c[0]].push(c); W[c[1]].push(c) };
    let qh = 0, conf = 0, rl = 1, rc = 0, ri = 1, st = 0, nr = 2000, nrd = 0, LC = [];
    ok = 1;
    asg(0);
    for (const c of cls) c.length > 1 ? att(c) : !c.length || vl[c[0]] < 0 ? ok = 0 : vl[c[0]] || asg(c[0]);
    const prop = () => {
      while (qh < tr.length) {
        const f = tr[qh++] ^ 1, ws = W[f];
        let i = 0, j = 0;
        work += ws.length;
        while (i < ws.length) {
          const c = ws[i++];
          if (c.x) continue;
          if (c[0] == f) c[0] = c[1], c[1] = f;
          if (vl[c[0]] > 0) { ws[j++] = c; continue }
          let k = 2;
          while (k < c.length && vl[c[k]] < 0) k++;
          if (k < c.length) { c[1] = c[k]; c[k] = f; W[c[1]].push(c); continue }
          ws[j++] = c;
          if (vl[c[0]] < 0) { while (i < ws.length) ws[j++] = ws[i++]; ws.length = j; return c }
          asg(c[0], c);
        }
        ws.length = j;
      }
    };
    const bk = l => { for (const m = tl[l]; tr.length > m;) { const x = tr.pop(); vl[x] = vl[x ^ 1] = 0 } tl.length = l; qh = tr.length; rp = 0 };
    const luby = i => { for (let k = 1; ; k++) { if (i == (1 << k) - 1) return 1 << k - 1; if (i < (1 << k) - 1) return luby(i - (1 << k - 1) + 1) } };
    // BP: m[2i+d] = log-odds message from the row (d=0) / column (d=1) through cell i
    const PT = [[.001, 6, 10], [.01, 6, 10], [.001, 3, 5], [.03, 6, 10], [.001, 10, 20]], Z = 99 * 99;
    const m = new Float64Array(2 * n), F = new Float64Array(Z), G = new Float64Array(Z), PB = new Float64Array(Z), wf = new Float64Array(99), we = new Float64Array(99), PZ = new Int32Array(99), Lo = new Int32Array(99), Hi = new Int32Array(99);
    const gs = i => vl[2 * i + 2] > 0 ? 1 : vl[2 * i + 2] < 0 ? 0 : -1, sc = i => m[2 * i] + m[2 * i + 1];
    let ep = 0, [CL, IT, RF] = PT[0], ee = 600, R = [], rp = 0, sb = 1e9, it0 = 30;
    const bl = L => {
      const x = X[L], c = C[L] || [], k = c.length, N = x.length + 2, M = N + 1, dd = +(L >= h);
      if (x.every(i => gs(i) >= 0)) return;
      wf[0] = wf[N - 1] = 0; we[0] = we[N - 1] = 1;
      for (let i = 1; i < N - 1; i++) { const v = gs(x[i - 1]), q = v < 0 ? Math.min(1 - CL, Math.max(CL, 1 / (1 + Math.exp(-m[2 * x[i - 1] + 1 - dd])))) : v; wf[i] = q; we[i] = 1 - q }
      // run product of wf over [i, i+l) via prefix products + zero counts; Lo/Hi[j] = window where prefix/suffix j can be nonzero
      PB[0] = 1; PZ[0] = 0;
      for (let i = 0; i < N; i++) wf[i] ? (PB[i + 1] = PB[i] * wf[i], PZ[i + 1] = PZ[i]) : (PB[i + 1] = PB[i], PZ[i + 1] = PZ[i] + 1);
      const pr = (i, l) => PZ[i + l] == PZ[i] ? PB[i + l] / PB[i] : 0;
      Lo[0] = 0; Hi[k] = N;
      for (let j = 0; j < k; j++) Lo[j + 1] = Lo[j] + c[j] + 1;
      for (let j = k; j--;) Hi[j] = Hi[j + 1] - c[j] - 1;
      let u = N;
      F[0] = 1;
      for (let i = 1; i <= Hi[0]; i++) F[i] = we[i - 1] * F[i - 1];
      for (let j = 1, b; j <= k; j++) {
        b = j * M; F[b + Lo[j] - 1] = 0; u += 3 * (Hi[j] - Lo[j] + 1);
        for (let i = Lo[j], p; i <= Hi[j]; i++) p = i - c[j - 1], F[b + i] = we[i - 1] * F[b + i - 1] + we[p - 1] * pr(p, c[j - 1]) * F[b - M + p - 1];
      }
      G[k * M + N] = 1;
      for (let i = N; i-- > Lo[k];) G[k * M + i] = we[i] * G[k * M + i + 1];
      for (let j = k, b; j--;) {
        b = j * M; G[b + Hi[j] + 2] = 0;
        for (let i = Hi[j] + 1, e; i >= Lo[j]; i--) e = i + c[j], G[b + i] = we[i] * G[b + i + 1] + (e < N ? pr(i, c[j]) * we[e] * G[b + M + e + 1] : 0);
      }
      work += u;
      for (let i = 1, j0 = 0, j1 = 0; i < N - 1; i++) {
        while (Hi[j0] < i) j0++;
        while (j1 < k && Lo[j1 + 1] <= i) j1++;
        if (gs(x[i - 1]) < 0) {
          let e = 0;
          for (let j = j0; j <= j1; j++) e += F[j * M + i] * G[j * M + i + 1];
          m[2 * x[i - 1] + dd] = Math.max(-50, Math.min(50, Math.log(Math.max(1e-300, F[k * M + N] - e * we[i]) / (e * wf[i]))));
        }
      }
    };
    if (ok && prop()) ok = 0;
    // yields when the budget slice runs out; resumed with a bigger lim to continue, or lim=0 to stop
    while (ok && (work < lim || (yield, work < lim))) {
      const c = prop();
      if (c) {
        conf++;
        if (!tl.length) { ok = 0; break }
        // first-UIP learning with local minimization
        let cnt = 0, p = -1, ix = tr.length, cl = c, bl2 = 0, mi = 1;
        const out = [0];
        for (; ;) {
          for (const q of cl) {
            const v = q >> 1;
            if (q == p || seen[v] || !lev[v]) continue;
            seen[v] = 1;
            lev[v] == tl.length ? cnt++ : out.push(q);
          }
          while (!seen[tr[--ix] >> 1]);
          p = tr[ix]; cl = rsn[p >> 1]; seen[p >> 1] = 0;
          if (!--cnt) break;
        }
        out[0] = p ^ 1;
        const o2 = out.filter((q, i) => !i || !rsn[q >> 1] || rsn[q >> 1].some(r => r != (q ^ 1) && !seen[r >> 1] && lev[r >> 1]));
        for (const q of out) seen[q >> 1] = 0;
        o2.lbd = 0; st++;
        o2.forEach((q, i) => { const lv = lev[q >> 1]; if (ls[lv] != st) ls[lv] = st, o2.lbd++; if (i && lv > bl2) bl2 = lv, mi = i });
        if (o2.length > 1) [o2[1], o2[mi]] = [o2[mi], o2[1]];
        bk(bl2);
        if (o2.length > 1) att(o2), LC.push(o2);
        if (conf >= nr) {
          nr += 2000 + 300 * ++nrd;
          LC.sort((a, b) => b.lbd - a.lbd);
          const hl = LC.length >> 1;
          LC = LC.filter((c, i) => i >= hl || c.lbd < 3 || rsn[c[0] >> 1] == c && vl[c[0]] > 0 || (c.x = 1, 0));
        }
        asg(o2[0], o2.length > 1 ? o2 : null);
        sb++;
        if (conf >= ee) { [CL, IT, RF] = PT[++ep % 5]; ee = conf + 600 * 1.3 ** ep; m.fill(0); it0 = 30; sb = 1e9; bk(0) }
        else if (++rc >= rl * 100) rc = 0, rl = luby(++ri), bk(0);
        continue;
      }
      while (rp < R.length && vl[2 * R[rp] + 2]) rp++;
      if (rp >= R.length || sb >= RF) {
        for (let t = 0; t < it0; t++) for (let L = 0; L < h + w; L++) bl(L);
        it0 = IT; sb = rp = 0;
        R = [];
        for (let i = 0; i < n; i++) vl[2 * i + 2] || R.push(i);
        R.sort((a, b) => Math.abs(sc(b)) - Math.abs(sc(a)));
      }
      let d = rp < R.length ? 2 * R[rp] + 2 + +(sc(R[rp]) <= 0) : 0;
      for (let v = n + 1; !d && v < nv; v++) vl[2 * v] || (d = 2 * v + 1);
      if (!d) break;
      tl.push(tr.length);
      asg(d);
    }
    ok = ok && tr.length == nv && !prop();
  } catch { ok = 0 }
  let o = '';
  for (let y = 0; y < h; y++) { for (let x = 0; x < w; x++) o += vl[2 * (y * w + x) + 2] > 0 ? '#' : '.'; o += '\n' }
  fs.mkdirSync(O + '/' + id, { recursive: true });
  fs.writeFileSync(O + '/' + id + '/solution.txt', o);
};
// round 1 spreads 40% of the budget over all puzzles; later rounds resume unsolved ones, splitting what is left
let V = ids.map(solve), P = .4;
for (; V.length && B - work > 1e7; P = 1) V = V.filter((g, t) => (lim = work + (B * P - work) / (V.length - t), !g.next().done));
lim = 0;
V.map(g => g.next());
