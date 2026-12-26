// The trail network and the ride generator. Nothing in here touches the screen.
export const BOX = [-107.15, 32.0, -106.4, 32.65];
const KX = 94100, KY = 110900, MI = 1609.344;

export function decode(s) {
  const out = []; let i = 0, a = 0, b = 0;
  while (i < s.length) {
    const v = [0, 0];
    for (let k = 0; k < 2; k++) {
      let sh = 0, r = 0, c;
      do { c = s.charCodeAt(i++) - 63; r |= (c & 31) << sh; sh += 5; } while (c >= 32);
      v[k] = r & 1 ? ~(r >> 1) : r >> 1;
    }
    a += v[0]; b += v[1]; out.push([b / 1e5, a / 1e5]);
  }
  return out;
}
export const dist = (p, q) => Math.hypot((p[0] - q[0]) * KX, (p[1] - q[1]) * KY);
export const lineLen = P => { let s = 0; for (let i = 1; i < P.length; i++) s += dist(P[i - 1], P[i]); return s; };
export const miles = m => m / MI;
const hash = s => { let h = 5381; for (let i = 0; i < s.length; i++) h = (h * 33 ^ s.charCodeAt(i)) >>> 0; return h.toString(36) + s.length.toString(36); };
const nk = p => p[0].toFixed(5) + ',' + p[1].toFixed(5);

// kind: T two-track, G dirt road, N narrow path, F foot, R paved road
// closed: M military, W wildlife refuge, J research range, X wilderness, N posted no vehicles
// land: P private, S state trust, '' public or public road. src: O OpenStreetMap, U USGS, B BLM, C Census, S satellite, Y yours
export class Network {
  constructor(data) {
    this.names = data.names;
    this.base = data.edges.map((e, i) => ({ i, k: e[0], c: e[1], pv: e[2], src: e[3], guess: e[4], d: e[5], n: data.names[e[6]], L: e[7], P: decode(e[8]), key: hash(e[8]), w: e[9] || 0, was: e[10] ? e[10].split(',') : [] }));   // w: 0 not measured, 1 looks tight, 2 in between, 3 wide. was: this piece's keys in older map data
    this.rebuild([], {});
  }
  // mine: [{id, name, kind, P}], over: {key: {k, d, gone}}
  rebuild(mine, over) {
    let E = this.base.map(e => { let o = over[e.key]; for (const k of e.was) o ||= over[k]; return o ? { ...e, k: o.k || e.k, w: o.k ? 0 : e.w, d: o.d || e.d, gone: !!o.gone, guess: o.k ? 0 : e.guess } : e; });
    for (const t of mine) E = this.attach(E, t);
    this.edges = E.map((e, i) => (e.i === i ? e : { ...e, i }));
    const ids = new Map(), pos = [], adj = [];
    const id = p => { const k = nk(p); let v = ids.get(k); if (v === undefined) { v = pos.length; ids.set(k, v); pos.push(p); adj.push([]); } return v; };
    for (const e of this.edges) { e.a = id(e.P[0]); e.b = id(e.P[e.P.length - 1]); adj[e.a].push(e.i); if (e.b !== e.a) adj[e.b].push(e.i); }
    this.pos = pos; this.adj = adj;
  }
  // Join a drawn trail to whatever it touches: each end within 60 m of a trail is connected there.
  attach(E, t) {
    const P = t.P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]);
    E = E.slice();
    for (const end of [0, 1]) {
      const p = end ? P[P.length - 1] : P[0]; let best = null;
      for (let i = 0; i < E.length; i++) {
        const e = E[i]; if (e.k === 'F' || e.id === t.id) continue;
        const q0 = e.P[0], pad = e.L / KX + .001; if (Math.abs(q0[0] - p[0]) > pad || Math.abs(q0[1] - p[1]) > pad) continue;
        for (let s = 0; s < e.P.length - 1; s++) {
          const a = e.P[s], b = e.P[s + 1], dx = (b[0] - a[0]) * KX, dy = (b[1] - a[1]) * KY, l = dx * dx + dy * dy;
          const f = l ? Math.max(0, Math.min(1, ((p[0] - a[0]) * KX * dx + (p[1] - a[1]) * KY * dy) / l)) : 0;
          const q = [a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1])], d = dist(p, q);
          if (d < 60 && (!best || d < best.d)) best = { d, i, s, q: [+q[0].toFixed(5), +q[1].toFixed(5)] };
        }
      }
      if (!best) continue;
      const e = E[best.i], q = best.q;
      if (nk(q) !== nk(e.P[0]) && nk(q) !== nk(e.P[e.P.length - 1])) {
        const A = e.P.slice(0, best.s + 1).concat([q]), B = [q].concat(e.P.slice(best.s + 1));
        if (nk(A[A.length - 2]) === nk(q)) A.pop(); if (nk(B[1]) === nk(q)) B.shift();
        E[best.i] = { ...e, i: -1, P: A, L: lineLen(A) }; E.push({ ...e, i: -1, P: B, L: lineLen(B) });
      }
      if (nk(q) !== nk(p)) end ? P.push(q) : P.unshift(q);
    }
    E.push({ i: -1, k: t.kind || 'T', c: '', pv: '', src: 'Y', guess: 0, d: t.d || 2, n: t.name || 'My trail', L: lineLen(P), P, key: t.id, id: t.id });
    return E;
  }
}

// Average moving speed in mph by difficulty. These are starting guesses, not measurements.
export const SPEED = {
  truck: { G: 28, R: 35, T: [0, 17, 11, 6, 2.5] },
  sxs: { G: 30, R: 30, T: [0, 20, 14, 9, 4] },
  bike: { G: 30, R: 30, T: [0, 21, 15, 10, 5], N: [0, 14, 11, 8, 5] }
};
const minutes = (e, v) => { const s = SPEED[v], t = s[e.k] === undefined ? s.T : s[e.k]; return miles(e.L) / (Array.isArray(t) ? t[e.d] : t) * 60; };

export function usable(e, o) {
  if (e.c || e.gone || e.k === 'F') return false;
  if (e.k === 'N' && o.vehicle !== 'bike') return false;
  if (e.w === 1 && e.k === 'T' && o.vehicle !== 'bike' && !o.tight) return false;          // mapped as a track, but looks too narrow in the photos
  if (e.k === 'R' && !(o.vehicle === 'truck' && o.paved) && e.L > 160) return false;   // off-road machines may cross a road, not ride along it
  if (e.pv === 'P' && !o.priv) return false;
  if (e.pv === 'S' && !o.state) return false;
  if (e.d > o.diff && e.k !== 'R') return false;
  return true;
}
class Heap {
  constructor() { this.a = []; }
  push(k, v) { const a = this.a; let i = a.push([k, v]) - 1; while (i) { const p = (i - 1) >> 1; if (a[p][0] <= a[i][0]) break; [a[p], a[i]] = [a[i], a[p]]; i = p; } }
  pop() { const a = this.a, t = a[0], l = a.pop(); if (a.length) { a[0] = l; let i = 0; for (;;) { let c = 2 * i + 1; if (c >= a.length) break; if (c + 1 < a.length && a[c + 1][0] < a[c][0]) c++; if (a[i][0] <= a[c][0]) break; [a[c], a[i]] = [a[i], a[c]]; i = c; } } return t; }
}
function sssp(net, ok, T, src, max, cost, goal) {
  const n = net.pos.length, D = new Float64Array(n).fill(Infinity), M = new Float64Array(n), by = new Int32Array(n).fill(-1), h = new Heap();
  D[src] = 0; h.push(0, src);
  while (h.a.length) {
    const [d, u] = h.pop(); if (d > D[u]) continue; if (u === goal) break;
    for (const i of net.adj[u]) {
      if (!ok[i]) continue; const e = net.edges[i], v = e.a === u ? e.b : e.a, m = M[u] + T[i]; if (m > max) continue;
      const c = d + cost[i]; if (c < D[v]) { D[v] = c; M[v] = m; by[v] = i; h.push(c, v); }
    }
  }
  return { D, M, by };
}
function trace(net, r, src, dst) {
  const out = []; let u = dst, g = 0;
  while (u !== src && g++ < 5000) { const i = r.by[u]; if (i < 0) return null; const e = net.edges[i], v = e.a === u ? e.b : e.a; out.push([i, v === e.a ? 1 : -1]); u = v; }
  return out.reverse();
}

// o: {vehicle, minutes, diff 1-4, priv, state, paved, from:[lon,lat]|null, radius (m), rng}
export function generate(net, o) {
  const rnd = o.rng || Math.random, E = net.edges, ok = new Uint8Array(E.length), T = new Float64Array(E.length);
  for (let i = 0; i < E.length; i++) { ok[i] = usable(E[i], o) ? 1 : 0; T[i] = minutes(E[i], o.vehicle); }
  // connected pieces, so we never start on a scrap too small for the ride
  const N = net.pos.length, comp = new Int32Array(N).fill(-1), size = [];
  for (let s = 0; s < N; s++) {
    if (comp[s] >= 0) continue; const st = [s], id = size.length; comp[s] = id; let t = 0;
    while (st.length) { const u = st.pop(); for (const i of net.adj[u]) if (ok[i]) { const e = E[i], v = e.a === u ? e.b : e.a; if (e.k !== 'R') t += T[i] / 2; if (comp[v] < 0) { comp[v] = id; st.push(v); } } }
    size.push(t);
  }
  const want = o.minutes, starts = [];
  for (const e of E) {
    if (!ok[e.i] || e.k === 'R') continue;
    for (const u of [e.a, e.b]) {
      if (size[comp[u]] < want * .45) continue;
      const d = o.from ? dist(net.pos[u], o.from) : 0; if (o.from && d > o.radius) continue;
      let w = Math.sqrt(e.L);
      if (e.d === o.diff && o.diff > 1) w *= 14 * o.diff;                                   // begin close to the kind of trail asked for
      if (net.adj[u].some(i => E[i].k === 'G' || E[i].k === 'R')) w *= 3;                    // somewhere you can actually drive to
      if (o.from) w *= 1 / (1 + (d / (o.radius * .5)) ** 2);
      starts.push([w, u]);
    }
  }
  if (!starts.length) return { fail: o.from ? 'near' : 'none' };
  let tot = 0; for (const s of starts) tot += s[0];
  const pickStart = () => { let r = rnd() * tot; for (const s of starts) if ((r -= s[0]) <= 0) return s[1]; return starts[starts.length - 1][1]; };
  const found = [], t0 = Date.now(); let tries = 0;
  while (tries < 320 && (Date.now() - t0 < 700 || tries < 12)) {
    tries++;
    const s = pickStart(), cost = new Float64Array(E.length);
    for (const e of E) if (ok[e.i]) cost[e.i] = T[e.i] * (.6 + rnd() * 1.1) * (e.k === 'R' ? 6 : 1) * (e.d === o.diff ? .45 : e.k === 'G' && o.diff > 1 ? 1.5 : 1);
    const legs = rnd() < .5 ? 3 : 2, r1 = sssp(net, ok, T, s, want * .6, cost, -1), cand = [];
    const lo = want * (legs === 3 ? .2 : .32), hi = want * (legs === 3 ? .42 : .56);
    for (let v = 0; v < N; v++) if (r1.by[v] >= 0 && r1.M[v] >= lo && r1.M[v] <= hi) cand.push(v);
    if (!cand.length) continue;
    let path = trace(net, r1, s, cand[Math.floor(rnd() * cand.length)]); if (!path) continue;
    const used = new Set(), mark = p => { for (const [i] of p) if (!used.has(i)) { used.add(i); cost[i] *= 7; } };
    const endOf = p => { const [i, d] = p[p.length - 1]; return d > 0 ? E[i].b : E[i].a; };
    mark(path);
    if (legs === 3) {
      const u = endOf(path), r2 = sssp(net, ok, T, u, want * .5, cost, -1), c2 = [];
      for (let v = 0; v < N; v++) if (r2.by[v] >= 0 && v !== s && r2.M[v] >= want * .18 && r2.M[v] <= want * .42) c2.push(v);
      if (c2.length) { const p2 = trace(net, r2, u, c2[Math.floor(rnd() * c2.length)]); if (p2) { path = path.concat(p2); mark(p2); } }
    }
    const u = endOf(path), r3 = sssp(net, ok, T, u, want * 1.2, cost, s); if (u !== s) { const p3 = trace(net, r3, u, s); if (!p3) continue; path = path.concat(p3); }
    const R = describe(net, path, o), off = Math.abs(R.minutes - want) / want;
    if (off > .45) continue;
    const hit = R.byDiff[o.diff] / Math.max(1, R.minutes);
    R.score = 2.4 * off + 1.6 * R.repeat - (o.diff > 1 ? 1.8 * Math.min(1, hit * (o.diff > 2 ? 2.5 : 1.4)) : 0) + 2.5 * R.paved / R.length;
    found.push(R);
  }
  if (!found.length) return { fail: 'short' };
  // time asked for comes first: only look further off when nothing lands close
  const off = r => Math.abs(r.minutes - want) / want; let L = [];
  for (const cap of [.12, .25, .4]) { const few = found.filter(r => r.paved / r.length <= cap); if (few.length >= 4) { found.splice(0, found.length, ...few); break; } }   // this is about dirt: drop the road-heavy ones whenever enough others exist
  for (const lim of [.1, .18, .28, .45]) { L = found.filter(r => off(r) <= lim); if (L.length >= 3) break; }
  L.sort((a, b) => a.score - b.score);
  return { ride: L[Math.floor(rnd() * Math.min(4, L.length))], tried: tries, found: found.length };
}

// Look for an all-dirt ride first, then a little farther out, and use paved links only when nothing else is long enough.
export function pick(net, o, wider) {
  const R = [o.radius, ...(o.from && wider ? wider : [])], plans = []; if (o.vehicle === 'truck' && o.paved) for (const r of R) plans.push([false, r]); for (const r of R) plans.push([o.paved, r]);
  let best = null, fail = null;
  for (const [paved, radius] of plans) {
    const g = generate(net, { ...o, paved, radius }); if (!g.ride) { fail ||= g; continue; }
    const r = g.ride, short = Math.max(0, 1 - r.minutes / o.minutes), bad = Math.max(0, short - .2) * 2 + r.paved / r.length; if (!best || bad < best.bad) best = { bad, ride: r }; if (bad < .12) break;
  }
  return best ? { ride: best.ride } : fail;
}

export function describe(net, path, o) {
  const E = net.edges, seen = new Map(), byDiff = [0, 0, 0, 0, 0], nm = {}, P = []; let min = 0, len = 0, rep = 0, priv = 0, state = 0, paved = 0, un = 0;
  for (const [i, d] of path) {
    const e = E[i], m = minutes(e, o.vehicle); min += m; len += e.L; if (e.k !== 'R') byDiff[e.d] += m; else paved += e.L;
    if (seen.has(i)) rep += e.L; seen.set(i, 1); if (e.pv === 'P') priv += e.L; if (e.pv === 'S') state += e.L; if (e.guess || e.src === 'S') un += e.L; if (e.n && e.k !== 'R') nm[e.n] = (nm[e.n] || 0) + e.L;
    const Q = d > 0 ? e.P : e.P.slice().reverse(); for (let k = P.length ? 1 : 0; k < Q.length; k++) P.push(Q[k]);
  }
  return { path, P, vehicle: o.vehicle, minutes: min, length: len, repeat: rep / len, private: priv, state, paved, unconfirmed: un / len, byDiff, names: Object.entries(nm).sort((a, b) => b[1] - a[1]).map(x => x[0]).slice(0, 4), start: P[0] };
}

// Everything that belongs to the trail you tapped: same name and joined, or an unnamed line followed until it meets a junction.
export function wholeTrail(net, i) {
  const E = net.edges, s = E[i], got = new Set([i]), st = [i];
  while (st.length && got.size < 400) {
    const e = E[st.pop()];
    for (const u of [e.a, e.b]) {
      const nb = net.adj[u];
      for (const j of nb) { const f = E[j]; if (got.has(j) || f.k !== s.k) continue; if (s.n ? f.n === s.n : (nb.length === 2 && !f.n)) { got.add(j); st.push(j); } }
    }
  }
  return [...got];
}

// Streets, used only to get from where you are to a trail. e: [class, one-way, polyline]
const STREET = { motorway: 62, trunk: 52, primary: 38, secondary: 38, tertiary: 32, unclassified: 27, residential: 22, living_street: 12, service: 12, link: 35, track: 15 };
export class Streets {
  constructor(d) { this.edges = d.edges.map(e => { const P = decode(e[2]); return { h: d.kinds[e[0]], ow: e[1], P, L: lineLen(P) }; }); }
  // One graph of streets plus the dirt this vehicle may use. fast roads are for the truck only.
  build(net, o) {
    const E = [], ids = new Map(), pos = [], out = [], into = [], id = p => { const k = nk(p); let v = ids.get(k); if (v === undefined) { v = pos.length; ids.set(k, v); pos.push(p); out.push([]); into.push([]); } return v; };
    const add = (P, L, t, ow, paved, land = '') => { const i = E.length, a = id(P[0]), b = id(P[P.length - 1]); E.push({ P, L, t, m: land ? t * 6 + 2 : t, a, b, ow, paved, land }); out[a].push(i); into[b].push(i); if (!ow) { out[b].push(i); into[a].push(i); } };
    for (const e of this.edges) { if (o.vehicle !== 'truck' && (e.h === 'motorway' || e.h === 'trunk')) continue; add(e.P, e.L, miles(e.L) / STREET[e.h] * 60 + .05, e.ow, true); }
    // some trail systems can only be reached over land that is switched off for rides: used when there is no other way, and reported
    const any = { ...o, priv: true, state: true, diff: Math.max(3, o.diff) };
    for (const e of net.edges) if (e.k !== 'R' && usable(e, any)) add(e.P, e.L, minutes(e, o.vehicle) * 1.3, 0, false, e.pv === 'P' && !o.priv || e.pv === 'S' && !o.state ? e.pv : '');
    return { E, pos, ids, out, into };
  }
  // The way there and the way home. from: where you are, to: a spot on the network. Null if they don't connect.
  route(net, o, from, to) {
    const g = this.build(net, o), t = g.ids.get(nk([+to[0].toFixed(5), +to[1].toFixed(5)])) ?? g.ids.get(nk(to)); if (t === undefined) return null;
    const near = []; for (let i = 0; i < g.E.length; i++) {
      const e = g.E[i], pad = e.L / KX + .02; if (Math.abs(e.P[0][0] - from[0]) > pad || Math.abs(e.P[0][1] - from[1]) > pad) continue;
      let c = 0, b = null; for (let k = 1; k < e.P.length; k++) {
        const p = e.P[k - 1], q = e.P[k], dx = (q[0] - p[0]) * KX, dy = (q[1] - p[1]) * KY, l = dx * dx + dy * dy, f = l ? Math.max(0, Math.min(1, ((from[0] - p[0]) * KX * dx + (from[1] - p[1]) * KY * dy) / l)) : 0, x = [p[0] + f * (q[0] - p[0]), p[1] + f * (q[1] - p[1])], d = dist(from, x);
        if (!b || d < b.d) b = { d, k, x, at: c + f * Math.sqrt(l) }; c += Math.sqrt(l);
      }
      if (b.d < 1500) near.push({ i, ...b });
    }
    near.sort((a, b) => a.d - b.d);
    for (const s of near.slice(0, 12)) { const there = this.walk(g, s, t, false), home = there && this.walk(g, s, t, true); if (home) return { there, home, off: s.d }; }   // the nearest street might be cut off, so try a few
    return null;
  }
  walk(g, s, t, rev) {
    const n = g.pos.length, D = new Float64Array(n).fill(Infinity), by = new Int32Array(n).fill(-1), h = new Heap(), e0 = g.E[s.i], f = s.at / Math.max(1, e0.L);
    // leaving the start point: forward to b, or back to a when it is not one-way (the other way round when heading home)
    const put = (v, c) => { if (c < D[v]) { D[v] = c; by[v] = -2; h.push(c, v); } }; if (!e0.ow || !rev) put(e0.b, e0.m * (1 - f)); if (!e0.ow || rev) put(e0.a, e0.m * f);
    while (h.a.length) { const [d, u] = h.pop(); if (d > D[u]) continue; if (u === t) break; for (const i of (rev ? g.into : g.out)[u]) { const e = g.E[i], v = e.a === u ? e.b : e.a, c = d + e.m; if (c < D[v]) { D[v] = c; by[v] = i; h.push(c, v); } } }
    if (D[t] === Infinity) return null;
    const legs = []; let u = t, paved = 0, L = 0, min = 0, land = { P: 0, S: 0 }; while (by[u] >= 0) { const e = g.E[by[u]], v = e.a === u ? e.b : e.a; legs.push(e.b === u ? e.P : e.P.slice().reverse()); L += e.L; if (e.paved) paved += e.L; min += e.t; if (e.land) land[e.land] += e.L; u = v; }
    const stub = u === e0.b ? [s.x, ...e0.P.slice(s.k)] : [s.x, ...e0.P.slice(0, s.k).reverse()]; legs.push(stub); const sl = lineLen(stub); L += sl; min += e0.t * (u === e0.b ? 1 - f : f); if (e0.paved) paved += sl;
    let P = []; for (const q of legs.reverse()) for (const x of q) if (!P.length || dist(P[P.length - 1], x) > .5) P.push(x);
    if (rev) P.reverse(); return { P, L, minutes: min, paved, land };
  }
}
