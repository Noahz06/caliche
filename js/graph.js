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
    this.names = data.names; this.spots = new Map((data.starts || []).map(s => [nk(s), [s[2], data.names[s[3]] || '']]));   // checked places to start: [meters of dirt road from a main road, road name]
    const yard = new Set(data.yard || []);
    this.base = data.edges.map((e, i) => ({ i, yard: yard.has(i), k: e[0], c: e[1], pv: e[2], src: e[3], guess: e[4], d: e[5], n: data.names[e[6]], L: e[7], P: decode(e[8]), key: hash(e[8]), cv: +(data.tr?.[i * 3] ?? 4), hl: +(data.tr?.[i * 3 + 1] ?? 4), vw: +(data.tr?.[i * 3 + 2] ?? 4), up: data.up?.[i] || 0, dn: data.dn?.[i] || 0, L0: e[7] || 1, w: e[9] || 0, was: e[10] ? e[10].split(',') : [] }));   // cv, hl, vw: how curvy, hilly and scenic it is, 0-9, ranked against all the dirt here. up, dn: climb and drop in m over the first L0 m. w: 0 not measured, 1 looks tight, 2 in between, 3 wide, 4 no track shows in the photos. was: this piece's keys in older map data. yard: private, and runs past a house or through a farm or business
    this.rebuild([], {});
  }
  // mine: [{id, name, kind, P}], over: {key: {k, d, gone}}, blocks: [{id, p, why, v}]
  rebuild(mine, over, blocks = []) {
    this.mine = mine;
    let E = this.base.map(e => { let o = over[e.key]; for (const k of e.was) o ||= over[k]; return o ? { ...e, k: o.k || e.k, w: o.k ? 0 : e.w, d: o.d || e.d, gone: !!o.gone, guess: o.k ? 0 : e.guess } : e; });
    for (const t of mine) E = this.attach(E, t);
    for (const b of blocks) this.cut(E, b);
    this.rank = null;
    this.edges = E.map((e, i) => (e.i === i ? e : { ...e, i }));
    const ids = new Map(), pos = [], adj = [];
    const id = p => { const k = nk(p); let v = ids.get(k); if (v === undefined) { v = pos.length; ids.set(k, v); pos.push(p); adj.push([]); } return v; };
    for (const e of this.edges) { e.a = id(e.P[0]); e.b = id(e.P[e.P.length - 1]); adj[e.a].push(e.i); if (e.b !== e.a) adj[e.b].push(e.i); }
    this.pos = pos; this.adj = adj; this.ids = ids;
    const dirt = v => adj[v].some(i => { const e = this.edges[i]; return !e.c && !e.gone && e.k !== 'R' && e.k !== 'F'; }); for (const e of this.edges) if (e.k === 'R') e.link = e.L <= HOP && dirt(e.a) && dirt(e.b);   // a short bit of road with dirt at both ends, not a city block
  }
  // Where a ride can sensibly start, for every junction: how far up a dirt road it is, 0 on a main road. Infinity means you would already be off-roading to get there.
  access() { return Float64Array.from(this.pos, p => this.spots.get(nk(p))?.[0] ?? Infinity); }
  // Cut a trail where you couldn't get through. Both halves stay, joined by a few meters nobody in vehicle b.v or bigger can use.
  // stop marks that gap, stub marks the halves: fine for turning around on, but rides shouldn't head up one.
  cut(E, b) {
    let best = null; for (let i = 0; i < E.length; i++) {
      const e = E[i]; if (e.gone || e.stop || e.k === 'R') continue; const q = e.P[0], pad = e.L / KX + .0005; if (Math.abs(q[0] - b.p[0]) > pad || Math.abs(q[1] - b.p[1]) > pad) continue;
      const c = onLine(e.P, b.p); if (c.d < 40 && (!best || c.d < best.d)) best = { ...c, i };
    }
    if (!best) return; const e = E[best.i], L = lineLen(e.P); if (L < 14) { E[best.i] = { ...e, i: -1, stop: b.v, bid: b.id }; return; }
    const at = Math.max(6, Math.min(L - 6, best.at)), c = [part(e.P, 0, at - 4), part(e.P, at - 4, at + 4), part(e.P, at + 4, L)].map(P => P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]));
    c[1][0] = c[0][c[0].length - 1]; c[2][0] = c[1][c[1].length - 1];
    const v = e.stub && RANK[e.stub] > RANK[b.v] ? e.stub : b.v; E[best.i] = { ...e, i: -1, P: c[0], L: lineLen(c[0]), stub: v, bid: b.id }; E.push({ ...e, i: -1, P: c[1], L: lineLen(c[1]), stop: b.v, stub: null, bid: b.id }, { ...e, i: -1, P: c[2], L: lineLen(c[2]), stub: v, bid: b.id });
  }
  // Join a drawn trail to the trails it touches: each end to the nearest one within 60 m, and every trail it crosses.
  attach(E, t) {
    const P = t.P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]).filter((p, i, a) => !i || nk(p) !== nk(a[i - 1])); if (P.length < 2) return E;
    const W = weld(P, E, e => e.k !== 'F' && !e.gone && e.id !== t.id); E = E.slice(); for (const [i, at] of W.cuts) { const e = E[i], C = chop(e.P, at); E[i] = { ...e, i: -1, P: C[0], L: lineLen(C[0]) }; for (const Q of C.slice(1)) E.push({ ...e, i: -1, P: Q, L: lineLen(Q) }); }
    const C = chop(W.P, W.at); C.forEach((Q, j) => E.push({ i: -1, k: t.kind || 'T', c: '', pv: '', src: 'Y', guess: 0, d: t.d || 2, n: t.name || 'My trail', L: lineLen(Q), P: Q, key: C.length > 1 ? t.id + '.' + j : t.id, was: C.length > 1 ? [t.id] : [], id: t.id, cv: 4, hl: 4, vw: 4, up: 0, dn: 0, L0: 1, w: 0 }));
    return E;
  }
}

// Where a drawn line P meets the lines in E: at its ends (the nearest within reach) and at every crossing. Returns P with those spots in it,
// at: how far along P they are, cuts: Map of index in E to the spots to cut it at. Spots are rounded the same on both sides, so they become one junction.
export function weld(P, E, ok, reach = 60, ends = [1, 1]) {
  const cuts = new Map(), on = [], rd = p => [+p[0].toFixed(5), +p[1].toFixed(5)], put = (i, q) => cuts.has(i) ? cuts.get(i).push(q) : cuts.set(i, [q]); let x0 = 180, x1 = -180, y0 = 90, y1 = -90; for (const p of P) { x0 = Math.min(x0, p[0]); x1 = Math.max(x1, p[0]); y0 = Math.min(y0, p[1]); y1 = Math.max(y1, p[1]); }
  const best = [null, null], m = reach / KX * 1.3, C = [0]; for (let k = 1; k < P.length; k++) C.push(C[k - 1] + dist(P[k - 1], P[k]));
  E.forEach((e, i) => {
    if (!ok(e)) return; const q = e.P[0], pad = e.L / KX + m; if (q[0] < x0 - pad || q[0] > x1 + pad || q[1] < y0 - pad || q[1] > y1 + pad) return;
    for (const j of [0, 1]) if (ends[j]) { const c = onLine(e.P, j ? P[P.length - 1] : P[0]); if (c.d < reach && (!best[j] || c.d < best[j].d)) best[j] = { ...c, i }; }
    let last = -99; for (let b = 1; b < P.length; b++) {
      const p = P[b - 1], u = P[b], ux = Math.min(p[0], u[0]), vx = Math.max(p[0], u[0]), uy = Math.min(p[1], u[1]), vy = Math.max(p[1], u[1]);
      for (let a = 1; a < e.P.length; a++) {
        const c = e.P[a - 1], d = e.P[a]; if (Math.max(c[0], d[0]) < ux || Math.min(c[0], d[0]) > vx || Math.max(c[1], d[1]) < uy || Math.min(c[1], d[1]) > vy) continue;
        const rx = u[0] - p[0], ry = u[1] - p[1], sx = d[0] - c[0], sy = d[1] - c[1], z = rx * sy - ry * sx; if (!z) continue; const f = ((c[0] - p[0]) * sy - (c[1] - p[1]) * sx) / z, g = ((c[0] - p[0]) * ry - (c[1] - p[1]) * rx) / z; if (f < 0 || f > 1 || g < 0 || g > 1) continue;
        const at = C[b - 1] + f * (C[b] - C[b - 1]); if (at - last < 15) continue; last = at; const w = rd([p[0] + f * rx, p[1] + f * ry]); put(i, w); on.push([at, w]);   // traced over a trail, a line crosses it again and again, so once per 15 m will do
      }
    }
  });
  const L = C[C.length - 1], O = []; let A = on.sort((a, b) => a[0] - b[0]); const S = A.map(x => x[1]); let k = 0; for (let b = 0; b < P.length; b++) { while (k < A.length && A[k][0] < C[b]) { O.push(A[k][1]); k++; } O.push(P[b]); } while (k < A.length) O.push(A[k++][1]);
  for (const j of [0, 1]) if (best[j]) { const q = rd(best[j].x), e = j ? O[O.length - 1] : O[0]; put(best[j].i, q); S.push(e); if (nk(q) !== nk(e)) j ? O.push(q) : O.unshift(q); }
  return { P: O.filter((p, i) => !i || nk(p) !== nk(O[i - 1])), at: S, cuts, ends: best.map(b => b ? b.d : null) };
}
// Cut a line at spots that lie on it. Always gives at least one piece.
function chop(P, S) {
  const has = new Set(P.map(nk)); for (const q of S) { if (has.has(nk(q))) continue; let b = null, k = 1; for (let i = 1; i < P.length; i++) { const d = onLine([P[i - 1], P[i]], q).d; if (b === null || d < b) { b = d; k = i; } } P = P.slice(0, k).concat([q], P.slice(k)); has.add(nk(q)); }
  const at = new Set(S.map(nk)), out = []; let c = [P[0]]; for (let i = 1; i < P.length; i++) { c.push(P[i]); if (i < P.length - 1 && at.has(nk(P[i]))) { out.push(c); c = [P[i]]; } } out.push(c); return out.length > 1 ? out.filter(Q => Q.length > 2 || nk(Q[0]) !== nk(Q[1])) : out;
}
// The closest spot on a line to p: how far off it is, and how far along.
export function onLine(P, p) {
  let c = 0, b = { d: Infinity, at: 0 }; for (let k = 1; k < P.length; k++) {
    const a = P[k - 1], q = P[k], dx = (q[0] - a[0]) * KX, dy = (q[1] - a[1]) * KY, l = dx * dx + dy * dy, f = l ? Math.max(0, Math.min(1, ((p[0] - a[0]) * KX * dx + (p[1] - a[1]) * KY * dy) / l)) : 0, x = [a[0] + f * (q[0] - a[0]), a[1] + f * (q[1] - a[1])], d = dist(p, x);
    if (d < b.d) b = { d, at: c + f * Math.sqrt(l), x }; c += Math.sqrt(l);
  }
  return b;
}
// The stretch of a line from a to b meters along it.
export function part(P, a, b) {
  const out = [], at = (i, m) => { const f = m; return [P[i - 1][0] + f * (P[i][0] - P[i - 1][0]), P[i - 1][1] + f * (P[i][1] - P[i - 1][1])]; }; let c = 0;
  for (let i = 1; i < P.length; i++) { const l = dist(P[i - 1], P[i]), e = c + l; if (e >= a && c <= b && l) { if (!out.length) out.push(at(i, Math.max(0, (a - c) / l))); if (e >= b) { out.push(at(i, (b - c) / l)); break; } out.push(P[i]); } c = e; }
  return out;
}

const RANK = { truck: 1, sxs: 2, bike: 3 };   // if one can't get through, neither can anything bigger
const barred = (v, o) => !!v && RANK[o.vehicle] <= RANK[v];

// Minutes from the start of a route to each of its points, adding up to total. Uses each trail's own speed where the route follows the trail map.
export function timeline(net, P, v, total) {
  const out = [0]; let i = 0; const put = (n, m) => { let L = 0; for (let k = 1; k <= n; k++) L += dist(P[i + k - 1], P[i + k]); let c = 0; const t0 = out[i]; for (let k = 1; k <= n; k++) { c += dist(P[i + k - 1], P[i + k]); out.push(t0 + (L ? m * c / L : 0)); } i += n; };
  while (i < P.length - 1) {
    const u = net.ids.get(nk(P[i])), nx = nk(P[i + 1]); let hit = null; if (u !== undefined) for (const j of net.adj[u]) { const e = net.edges[j], n = e.P.length - 1; if (i + n >= P.length) continue; if ((e.a === u && nk(e.P[1]) === nx && nk(e.P[n]) === nk(P[i + n])) || (e.b === u && nk(e.P[n - 1]) === nx && nk(e.P[0]) === nk(P[i + n]))) { hit = e; break; } }
    if (hit) put(hit.P.length - 1, minutes(hit, v)); else put(1, miles(dist(P[i], P[i + 1])) / 15 * 60);
  }
  const t = out[out.length - 1] || 1; return out.map(x => x * total / t);
}

// Average moving speed in mph by difficulty. These are starting guesses. PACE corrects them with how fast you really go.
export const SPEED = {
  truck: { G: 28, R: 35, T: [0, 17, 11, 6, 2.5] },
  sxs: { G: 30, R: 30, T: [0, 20, 14, 9, 4] },
  bike: { G: 30, R: 30, T: [0, 21, 15, 10, 5], N: [0, 14, 11, 8, 5] }
};
const guessed = (e, v, L = e.L) => { const s = SPEED[v], t = s[e.k] === undefined ? s.T : s[e.k]; return miles(L) / (Array.isArray(t) ? t[e.d] : t) * 60; };
// PACE: {vehicle: {'T2': [minutes I guessed, minutes it took, meters]}}. Little data barely moves the guess, more data takes over.
export const PACE = {};
const bucket = e => e.k === 'G' ? 'G' : e.k + e.d, lim = x => Math.max(.4, Math.min(2.5, x));
export const paceOf = v => { let g = 15, t = 15; for (const b of Object.values(PACE[v] || {})) { g += b[0]; t += b[1]; } return lim(g / t); };   // over 1: faster than guessed
let memo = {}; const pace = (e, v) => { const k = v + bucket(e); if (memo[k]) return memo[k]; const b = PACE[v]?.[bucket(e)] || [0, 0]; return memo[k] = lim((b[0] + 10) / (b[1] + 10 / paceOf(v))); };
const minutes = (e, v) => guessed(e, v) / (e.k === 'R' ? 1 : pace(e, v));
export function learnPace(e, v, m, sec) {
  const b = (PACE[v] ||= {})[bucket(e)] ||= [0, 0, 0]; b[0] += guessed(e, v, m); b[1] += sec / 60; b[2] += m; if (b[1] > 300) { b[0] /= 2; b[1] /= 2; } memo = {};   // older rides slowly count for less
}
export function setPace(d) { for (const k in PACE) delete PACE[k]; for (const v in d || {}) if (RANK[v]) PACE[v] = d[v]; memo = {}; return PACE; }

const HOP = 400;   // m of road in a row a dirt bike ride may use to link trails
export function usable(e, o) {
  if (e.c || e.gone || e.k === 'F' || barred(e.stop, o)) return false;
  if (e.k === 'N' && o.vehicle !== 'bike') return false;
  if (e.w === 1 && e.k === 'T' && o.vehicle !== 'bike' && !o.tight) return false;          // mapped as a track, but looks too narrow in the photos
  if (e.k === 'R' && !(o.vehicle === 'truck' && o.paved) && e.L > 160 && !(o.vehicle === 'bike' && e.link)) return false;   // off-road machines may cross a road, not ride along it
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

// What each mood starts with. The sliders can still change it.
export const MOODS = {
  quick: { t: 'Quick rip', s: 'Short and curvy.', minutes: 45, diff: 2 },
  explore: { t: 'Explore', s: 'Lesser-known trails you haven’t ridden.', minutes: 120, diff: 2 },
  challenge: { t: 'Challenge', s: 'Rougher and steeper.', minutes: 90, diff: 3 },
  scenic: { t: 'Scenic', s: 'High ground and mountain views.', minutes: 120, diff: 2 },
  chill: { t: 'Chill', s: 'Easy, mellow dirt.', minutes: 75, diff: 1 }
};
const HARD = [0, 0, .35, .8, 1];
// 0-1: how well a trail suits the mood, nudged by what you have rated. taste: {curve, hill, view, hard} each -1..1, like: {key: -1..1}
function fit(e, o) {
  const c = e.cv / 9, h = e.hl / 9, v = e.vw / 9, x = HARD[e.d], g = e.k === 'G' ? 0 : 1, t = o.taste || {};
  const f = { quick: .6 * c + .25 * h + .15 * g, explore: .35 * c + .25 * h + .2 * v + (e.n ? 0 : .2 * g), challenge: .55 * x + .35 * h + .1 * c, scenic: .75 * v + .15 * h + .1 * c, chill: (e.d === 1 ? .5 : 0) + .3 * (1 - h) + .2 * v }[o.mood] ?? .45 * c + .3 * h + .15 * v + .1 * g;
  return Math.max(0, Math.min(1, f + .3 * ((t.curve || 0) * (c - .5) + (t.hill || 0) * (h - .5) + (t.view || 0) * (v - .5) + (t.hard || 0) * (x - .35)) + .25 * (o.like?.[e.key] || 0)));
}

// o: {vehicle, minutes, diff 1-4, priv, state, paved, mood, taste, like, rode: Uint8Array by edge, fresh, rng, and one of
//     from:[lon,lat] + radius (m), or drive: {min, land} by node + band:[lo, hi] minutes, or neither for anywhere.
//     goal:[lon,lat] with from: the ride has to go by the closest spot to it you can ride}
export function generate(net, o) {
  const rnd = o.rng || Math.random, E = net.edges, ok = new Uint8Array(E.length), T = new Float64Array(E.length), F = new Float64Array(E.length), W = new Float64Array(E.length), old = o.fresh ? (o.mood === 'explore' ? 4 : 2.2) : 1;
  for (let i = 0; i < E.length; i++) { const e = E[i]; if (!(ok[i] = usable(e, o) && !barred(e.stub, o) ? 1 : 0)) continue; T[i] = minutes(e, o.vehicle); F[i] = fit(e, o); W[i] = T[i] * (e.k === 'R' ? (o.vehicle === 'bike' ? 14 : 6) : Math.exp(1.8 * (.5 - F[i])) * (o.rode?.[i] ? old : 1) * (e.w === 4 ? 2.5 : 1)); }
  // connected pieces, so we never start on a scrap too small for the ride
  const N = net.pos.length, comp = new Int32Array(N).fill(-1), size = [];
  for (let s = 0; s < N; s++) {
    if (comp[s] >= 0) continue; const st = [s], id = size.length; comp[s] = id; let t = 0;
    while (st.length) { const u = st.pop(); for (const i of net.adj[u]) if (ok[i]) { const e = E[i], v = e.a === u ? e.b : e.a; if (e.k !== 'R') t += T[i] / 2; if (comp[v] < 0) { comp[v] = id; st.push(v); } } }
    size.push(t);
  }
  const want = o.minutes, starts = [], goal = new Set();
  if (o.goal) {
    let near = Infinity; const D = net.pos.map((p, v) => size[comp[v]] >= want * .45 && net.adj[v].some(i => ok[i] && E[i].k !== 'R') ? dist(p, o.goal) : Infinity); for (const d of D) if (d < near) near = d;
    if (near < 6000) D.forEach((d, v) => { if (d <= near + 350) goal.add(v); }); if (!goal.size) return { fail: 'near' };
  }
  for (const e of E) {
    if (!ok[e.i] || e.k === 'R') continue;
    for (const u of [e.a, e.b]) {
      if (size[comp[u]] < want * .45 || o.access && !(o.access[u] < Infinity)) continue;
      const d = o.from ? dist(net.pos[u], o.from) : 0; if (o.from && d > o.radius) continue;
      if (o.drive && !(o.drive.min[u] >= o.band[0] && o.drive.min[u] <= o.band[1])) continue;
      let w = Math.sqrt(e.L) * (.12 + F[e.i]) ** 3 * (e.w === 4 ? .15 : 1);                                          // begin close to the kind of trail asked for
      if (o.vehicle === 'bike' && o.drive?.paved) w /= 1 + miles(o.drive.paved[u]) / 2;   // and with little pavement on the way
      if (o.rode?.[e.i]) w /= old; if (o.drive?.land[u] > 30) w *= .1;                       // and where you can get to without crossing land that is switched off
      if (o.access) w /= 1 + o.access[u] / 4000; else if (net.adj[u].some(i => E[i].k === 'G' || E[i].k === 'R')) w *= 3;   // right off the pavement if possible
      if (o.from) w *= 1 / (1 + (d / (o.radius * .5)) ** 2);
      starts.push([w, u]);
    }
  }
  if (!starts.length) return { fail: o.from || o.drive ? 'near' : 'none' };
  let tot = 0; for (const s of starts) tot += s[0];
  const pickStart = () => { let r = rnd() * tot; for (const s of starts) if ((r -= s[0]) <= 0) return s[1]; return starts[starts.length - 1][1]; };
  const found = [], t0 = Date.now(); let tries = 0;
  while (tries < 500 && (Date.now() - t0 < 700 || tries < 12)) {
    tries++;
    const s = pickStart(), cost = new Float64Array(E.length);
    for (const e of E) if (ok[e.i]) cost[e.i] = W[e.i] * (.6 + rnd() * 1.1);
    const legs = rnd() < .5 ? 3 : 2, r1 = sssp(net, ok, T, s, want * .6, cost, -1), cand = [];
    const lo = want * (legs === 3 ? .2 : .32), hi = want * (legs === 3 ? .42 : .56);
    for (let v = 0; v < N; v++) if (r1.by[v] >= 0 && r1.M[v] >= lo && r1.M[v] <= hi) cand.push(v);
    if (goal.size && !goal.has(s)) { cand.length = 0; for (const v of goal) if (r1.by[v] >= 0 && r1.M[v] <= want * .5) cand.push(v); }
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
    if (off > .45 || R.paved > R.length * (o.vehicle === 'bike' ? .06 : .5) || o.vehicle === 'bike' && R.hop > HOP) continue;                                      // mostly pavement is not a dirt ride
    let f = 0; for (const [i] of path) if (E[i].k !== 'R') f += F[i] * E[i].L; R.fit = f / Math.max(1, R.length - R.paved);
    R.score = 2.4 * off + 2 * R.repeat + 2.5 * R.dim / R.length + 2.5 * R.paved / R.length - 2.6 * R.fit - .12 * R.fun - (o.fresh ? (o.mood === 'explore' ? 1.4 : .7) * R.fresh : 0) + (o.vehicle === 'bike' && o.drive?.paved ? Math.min(5, .3 * miles(o.drive.paved[s])) : 0);
    found.push(R);
  }
  if (!found.length) return { fail: 'short' };
  return { found };
}

// A way around: from where you are (a spot on the network) to any of the targets, [[node, extra cost in minutes, tag]]. Null if none can be reached.
export function detour(net, o, from, targets) {
  const E = net.edges, N = net.pos.length, D = new Float64Array(N).fill(Infinity), by = new Int32Array(N).fill(-1), h = new Heap(); let s = null;
  for (const e of E) { if (!usable(e, o)) continue; const q = e.P[0], pad = e.L / KX + .003; if (Math.abs(q[0] - from[0]) > pad || Math.abs(q[1] - from[1]) > pad) continue; const c = onLine(e.P, from); if (c.d < 200 && (!s || c.d < s.d)) s = { ...c, e }; }
  if (!s) return null; const L = lineLen(s.e.P) || 1, f = s.at / L, t0 = minutes(s.e, o.vehicle), put = (v, c, i) => { if (c < D[v]) { D[v] = c; by[v] = i; h.push(c, v); } }; put(s.e.b, t0 * (1 - f), -2); put(s.e.a, t0 * f, -3);
  while (h.a.length) { const [d, u] = h.pop(); if (d > D[u]) continue; for (const i of net.adj[u]) { const e = E[i]; if (usable(e, o)) put(e.a === u ? e.b : e.a, d + minutes(e, o.vehicle), i); } }
  let b = null; for (const [v, x, tag] of targets) if (D[v] + x < (b ? b.c : Infinity)) b = { c: D[v] + x, v, tag }; if (!b) return null;
  const legs = []; let u = b.v; while (by[u] >= 0) { const e = E[by[u]]; legs.push(e.b === u ? e.P : e.P.slice().reverse()); u = e.b === u ? e.a : e.b; }
  legs.push(by[u] === -2 ? part(s.e.P, s.at, L) : part(s.e.P, 0, s.at).reverse()); const P = []; for (const q of legs.reverse()) for (const x of q) if (!P.length || dist(P[P.length - 1], x) > .5) P.push(x);
  if (P.length) P[P.length - 1] = net.pos[b.v]; return { P, L: lineLen(P), minutes: D[b.v], tag: b.tag };
}

// How early each trail shows as you zoom in: 0 always, 1 a bit closer, 2 closer still. Pieces that run on straight through junctions count as one
// long trail, and long, curvy, hilly ones with views come first.
export function ranks(net) {
  if (net.rank) return net.rank; const E = net.edges, up = Int32Array.from(E, (e, i) => i), find = i => { while (up[i] !== i) i = up[i] = up[up[i]]; return i; }, set = e => e.gone || e.k === 'R' ? '' : e.c ? 'X' : e.k === 'F' ? 'F' : 'D';
  const out = (e, v) => { const P = e.a === v ? e.P : e.P.slice().reverse(); let q = P[P.length - 1], s = 0; for (let k = 1; k < P.length; k++) { s += dist(P[k - 1], P[k]); if (s > 30) { q = P[k]; break; } } return Math.atan2((q[1] - P[0][1]) * KY, (q[0] - P[0][0]) * KX); };
  net.adj.forEach((A, v) => {
    const L = A.filter(i => set(E[i])).map(i => [i, out(E[i], v)]), pairs = []; for (let x = 0; x < L.length; x++) for (let y = x + 1; y < L.length; y++) { if (set(E[L[x][0]]) !== set(E[L[y][0]])) continue; let d = Math.abs(L[x][1] - L[y][1]); d = Math.abs(Math.PI - Math.min(d, 2 * Math.PI - d)); if (d < .85 || L.length === 2) pairs.push([d, L[x][0], L[y][0]]); }
    const used = new Set(); for (const [, a, b] of pairs.sort((p, q) => p[0] - q[0])) if (!used.has(a) && !used.has(b)) { used.add(a); used.add(b); up[find(a)] = find(b); }
  });
  const sum = new Map(); E.forEach((e, i) => { if (!set(e)) return; const g = find(i), t = sum.get(g) || [0, 0, set(e)]; t[0] += e.L; t[1] += e.L * (.42 * e.cv + .28 * e.hl + .3 * e.vw) / 9 * (e.k === 'G' ? .5 : 1) * (e.pv === 'P' ? .4 : 1) * (e.w === 4 ? .2 : 1); sum.set(g, t); });
  const score = t => Math.min(t[0], 16000) * (t[1] / t[0] + .05) ** 1.6, R = new Uint8Array(E.length), lev = new Map();
  const L = [...sum].filter(x => x[1][2] === 'D').sort((a, b) => score(b[1]) - score(a[1])), tot = L.reduce((s, x) => s + x[1][0], 0); let c = 0; for (const [g, t] of L) { lev.set(g, c < tot * .34 ? 0 : c < tot * .7 ? 1 : 2); c += t[0]; }
  for (const [g, t] of sum) if (t[2] !== 'D') lev.set(g, t[0] > 4000 ? 1 : 2);
  E.forEach((e, i) => { if (set(e)) R[i] = e.src === 'Y' ? 0 : lev.get(find(i)); }); return net.rank = R;
}

// Up to n different rides, best first. Looks for all-dirt rides first, then a wider area, and uses paved links only when nothing else is long enough.
// plans: [{band} or {radius}], tried in order.
export function choices(net, o, plans, n = 3) {
  const all = [], tries = []; let fail = null; if (o.vehicle === 'truck' && o.paved) tries.push(...plans.map((p, i) => [{ ...p, paved: false }, i])); tries.push(...plans.map((p, i) => [p, i + .5]));
  tries.sort((a, b) => a[1] - b[1]); if (o.access) tries.push(...tries.map(([p, s]) => [{ ...p, access: null }, s + 20])); const E = net.edges, out = [];   // a start in the middle of nowhere only when there is nothing else
  const choose = () => {
    out.length = 0; const L = all.slice().sort((a, b) => a.rank - b.rank);
    // good and different first, then good and somewhat alike, then whatever is left. The last set shown (o.avoid) counts as already picked.
    for (const [lim, gap, avoid] of [[.35, 1, o.avoid || []], [.6, 1, o.avoid || []], [.6, 9, []]]) for (const r of L) {
      if (out.length >= n) return; if (out.includes(r) || r.rank > L[0].rank + gap) continue;
      const mine = new Set(r.path.map(x => x[0])); let len = 0; for (const i of mine) len += E[i].L;
      if (avoid.concat(out).every(q => { let same = 0; for (const i of new Set(q.path.map(x => x[0]))) if (mine.has(i)) same += E[i].L; return same / len <= lim; })) out.push(r);
    }
  };
  for (const [p, step] of tries) {
    if (p.access === null && out.length) break;
    const g = generate(net, { ...o, ...p }); if (g.fail) { fail ||= g; continue; }
    for (const r of g.found) { const short = Math.max(0, 1 - r.minutes / o.minutes); r.bad = Math.max(0, short - .2) * 2 + r.paved / r.length; r.wide = Math.floor(step); r.rank = r.score + 4 * r.bad + 2 * r.wide; all.push(r); }
    choose(); if (out.length >= n && out.every(r => r.bad < .12)) break;
  }
  return out.length ? { rides: out } : fail;
}

const lin = (x, a, b) => Math.max(0, Math.min(1, (x - a) / (b - a)));
export function describe(net, path, o) {
  const E = net.edges, seen = new Map(), byDiff = [0, 0, 0, 0, 0], nm = {}, P = []; let min = 0, len = 0, rep = 0, priv = 0, state = 0, paved = 0, un = 0, cv = 0, hl = 0, vw = 0, dim = 0, up = 0, fresh = 0, gr = 0, run = 0, hop = 0;
  for (const [i, d] of path) {
    const e = E[i], m = minutes(e, o.vehicle); min += m; len += e.L; if (e.k !== 'R') { byDiff[e.d] += m; cv += e.cv * e.L; hl += e.hl * e.L; vw += e.vw * e.L; if (!o.rode?.[i]) fresh += e.L; if (e.k === 'G') gr += e.L; if (e.w === 4) dim += e.L; if (e.L > 60) run = 0; } else { paved += e.L; run += e.L; hop = Math.max(hop, run); } up += (d > 0 ? e.up : e.dn) * e.L / e.L0;
    if (seen.has(i)) rep += e.L; seen.set(i, 1); if (e.pv === 'P') priv += e.L; if (e.pv === 'S') state += e.L; if (e.guess || e.src === 'S') un += e.L; if (e.n && e.k !== 'R') nm[e.n] = (nm[e.n] || 0) + e.L;
    const Q = d > 0 ? e.P : e.P.slice().reverse(); for (let k = P.length ? 1 : 0; k < Q.length; k++) P.push(Q[k]);
  }
  const dirt = Math.max(1, len - paved); cv /= dirt; hl /= dirt; vw /= dirt;
  // fun, 1-10: curves, hills and views, plus a little for loops, minus pavement and wide graded roads
  const fun = 1 + .9 * Math.max(0, Math.min(10, 10 * (.42 * lin(cv, 1, 8) + .28 * lin(hl, 1, 8) + .15 * lin(vw, 1, 8.5) + .15 * (1 - rep / len)) - 6 * paved / len - 1.5 * gr / dirt));
  return { path, P, fun, curve: cv, hill: hl, view: vw, climb: up, fresh: fresh / dirt, keys: [...seen.keys()].map(i => E[i].key), vehicle: o.vehicle, from: o.access === undefined ? undefined : net.spots.get(nk(P[0])) || null, minutes: min, length: len, repeat: rep / len, private: priv, state, dim, paved, hop, unconfirmed: un / len, byDiff, names: Object.entries(nm).sort((a, b) => b[1] - a[1]).map(x => x[0]).slice(0, 4), start: P[0] };
}

// The spots along P where you could take the wrong way. at(key) gives the lines leaving that junction. Returns [{i: index in P, t: what to do}]
export function forks(P, at) {
  const out = [], head = (a, b) => Math.atan2((b[0] - a[0]) * KX, (b[1] - a[1]) * KY) * 57.2958, norm = x => ((x + 540) % 360) - 180, far = (Q, m = 28) => { let s = 0; for (let i = 1; i < Q.length; i++) { const l = dist(Q[i - 1], Q[i]); if (s + l >= m) { const f = (m - s) / l; return [Q[i - 1][0] + f * (Q[i][0] - Q[i - 1][0]), Q[i - 1][1] + f * (Q[i][1] - Q[i - 1][1])]; } s += l; } return Q[Q.length - 1]; };
  const slice = (i, s) => { const Q = [P[i]]; let l = 0; for (let k = i + s; k >= 0 && k < P.length && l < 40; k += s) { l += dist(P[k], Q[Q.length - 1]); Q.push(P[k]); } return Q; };
  for (let i = 1; i < P.length - 1; i++) {
    const back = nk(P[i - 1]) === nk(P[i + 1]); if (back) { out.push({ i, t: 'Turn around' }); continue; }
    const L = at(nk(P[i])); if (!L || L.length < 3) continue;
    const c = P[i], into = head(far(slice(i, -1)), c), turn = norm(head(c, far(slice(i, 1))) - into), was = nk(P[i - 1]), next = nk(P[i + 1]);
    const other = L.filter(Q => { const k = nk(Q[1]); return k !== was && k !== next; }).map(Q => norm(head(c, far(Q)) - into)).filter(x => Math.abs(x) < 150); if (!other.length) continue;
    const t = Math.abs(turn); let say = '';
    if (t >= 40) say = (t > 125 ? 'Sharp ' : '') + (turn < 0 ? 'left' : 'right');
    else { const close = other.filter(x => Math.abs(x) < 50); if (close.length) { const l = close.some(x => x < turn), g = close.some(x => x > turn); say = l && g ? 'Stay in the middle' : l ? 'Keep right' : 'Keep left'; } }
    if (say) out.push({ i, t: say[0].toUpperCase() + say.slice(1) });
  }
  return out;
}
export const netForks = (net, P) => forks(P, k => { const v = net.ids.get(k); return v === undefined ? null : net.adj[v].filter(i => !net.edges[i].gone).map(i => { const e = net.edges[i]; return e.a === v ? e.P : e.P.slice().reverse(); }); });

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

// Streets, used only to get from where you are to a trail. e: [class, one-way, polyline, 1 if it is dirt]
const STREET = { motorway: 62, trunk: 52, primary: 38, secondary: 38, tertiary: 32, unclassified: 27, residential: 22, living_street: 12, service: 12, link: 35, track: 15 };
// How much worse a mile of pavement feels than a mile of dirt when picking the way for a dirt bike. Pavement eats knobby tires, so it goes well out of
// its way for dirt, and fast or busy roads count four times over. Land that is switched off still costs more than any of it.
export const TIRE = { mile: 12, busy: 4, land: 120 };
export class Streets {
  constructor(d) { this.edges = d.edges.map(e => { const P = decode(e[2]); return { h: d.kinds[e[0]], ow: e[1], dirt: !!e[3], P, L: lineLen(P) }; }); }
  // Drawn trails joined to the streets they reach or cross. Done once per version of the trail map. Never joined to a highway.
  tie(net) {
    if (this.tied?.edges === net.edges) return this.tied; let S = this.edges; const Y = new Map(), join = [], ends = new Set((net.mine || []).flatMap(t => [t.P[0], t.P[t.P.length - 1]]).map(nk));
    for (const e of net.edges) {
      if (e.src !== 'Y' || e.gone || e.k === 'F' || e.stop) continue; const W = weld(e.P, S, x => !/motorway|trunk|link/.test(x.h), 60, [0, 0]), at = W.at; let near = [];
      // an end may already reach a trail, so its own spot is tied to the street as well. One that touches nothing gets a longer reach
      for (const p of e.P) if (ends.has(nk(p))) { let b = null; const v = net.ids.get(nk(p)), lone = v !== undefined && net.adj[v].length === 1, far = lone ? 120 : 60; S.forEach((x, i) => { if (/motorway|trunk|link/.test(x.h)) return; const q = x.P[0], pad = x.L / KX + .0015; if (Math.abs(q[0] - p[0]) > pad || Math.abs(q[1] - p[1]) > pad) return; const c = onLine(x.P, p); if (c.d < far && (!b || c.d < b.d)) b = { ...c, i }; }); if (b) near.push([p, b]); }
      for (const [p, b] of near) { const q = [+b.x[0].toFixed(5), +b.x[1].toFixed(5)]; W.cuts.has(b.i) ? W.cuts.get(b.i).push(q) : W.cuts.set(b.i, [q]); at.push(p); if (nk(p) !== nk(q)) join.push([p, q]); }
      if (!W.cuts.size) continue; S = S.slice(); for (const [i, c] of W.cuts) { const x = S[i], C = chop(x.P, c); S[i] = { ...x, P: C[0], L: lineLen(C[0]) }; for (const Q of C.slice(1)) S.push({ ...x, P: Q, L: lineLen(Q) }); } Y.set(e.i, chop(W.P, at));
    }
    return this.tied = { edges: net.edges, S, Y, join };
  }
  // One graph of streets plus the dirt this vehicle may use. fast roads are for the truck only.
  build(net, o, out4) {
    const E = [], ids = new Map(), pos = [], out = [], into = [], road = [], id = p => { const k = nk(p); let v = ids.get(k); if (v === undefined) { v = pos.length; ids.set(k, v); pos.push(p); out.push([]); into.push([]); } return v; };
    const knob = o.vehicle === 'bike' && !out4, tied = this.tie(net);
    const add = (P, L, t, ow, paved, land = '', slow = 1, busy = 1, up = 0, dn = 0) => { const i = E.length, a = id(P[0]), b = id(P[P.length - 1]); E.push({ slow, busy, up, dn, P, L, t, m: land ? (knob ? miles(L) * TIRE.land : t * 6) + 2 : knob && paved ? miles(L) * TIRE.mile * busy + t : t * slow, a, b, ow, paved, land }); out[a].push(i); into[b].push(i); if (!ow) { out[b].push(i); into[a].push(i); } };
    for (const e of tied.S) { if (o.vehicle !== 'truck' && (e.h === 'motorway' || e.h === 'trunk')) continue; add(e.P, e.L, miles(e.L) / (e.dirt ? Math.min(20, STREET[e.h]) : STREET[e.h]) * 60 + .05, e.ow, !e.dirt, '', 1, /primary|secondary|link/.test(e.h) ? TIRE.busy : 1); if (!/motorway|service|track/.test(e.h)) road[ids.get(nk(e.P[0]))] = road[ids.get(nk(e.P[e.P.length - 1]))] = 1; }
    // some trail systems can only be reached over land that is switched off for rides: used when there is no other way, and reported
    const any = { ...o, priv: true, state: true, diff: out4 ? 4 : Math.max(3, o.diff) };
    for (const e of net.edges) {   // your own trails, however hard you rated them, and preferred over anything else like them
      if (e.src !== 'Y' || !usable(e, { ...any, diff: 4 })) continue; const t = minutes(e, o.vehicle); for (const P of tied.Y.get(e.i) || [e.P]) { const L = lineLen(P); add(P, L, t * L / Math.max(1, e.L) * (out4 || o.nav ? 1 : 1.3), 0, false, '', o.nav ? .3 : 1); E[E.length - 1].own = e.n; }
    }
    for (const P of tied.join) { add(P, lineLen(P), miles(lineLen(P)) / 8 * 60, 0, false); E[E.length - 1].tie = 1; }
    if (o.nav) {   // straight to a spot: hard but not extreme trails, and never past a house or through a farm or business
      for (const e of net.edges) if (e.k !== 'R' && e.src !== 'Y' && !e.yard && usable(e, { ...any, diff: 3, priv: o.priv })) add(e.P, e.L, minutes(e, o.vehicle), 0, false, e.pv, (e.pv === 'P' ? 1.3 : 1) * (e.w === 4 ? 2.5 : 1) * (e.d > 2 ? 1.3 : 1), 1, e.up * e.L / e.L0, e.dn * e.L / e.L0);
    } else for (const e of net.edges) if (e.k !== 'R' && e.src !== 'Y' && usable(e, any)) add(e.P, e.L, minutes(e, o.vehicle) * (out4 ? 1 : 1.3), 0, false, e.pv === 'P' && !o.priv || e.pv === 'S' && !o.state ? e.pv : '', out4 && e.d > 2 ? e.d - 1 : 1);
    return { E, pos, ids, out, into, road, at: k => { const v = ids.get(k); return v === undefined ? null : [...new Set([...out[v], ...into[v]])].map(i => E[i].a === v ? E[i].P : E[i].P.slice().reverse()); } };
  }
  // The closest spots on the graph to where you are.
  snap(g, from, max = 1500, n = 12) {
    const near = []; for (let i = 0; i < g.E.length; i++) {
      const e = g.E[i], pad = e.L / KX + .02; if (Math.abs(e.P[0][0] - from[0]) > pad || Math.abs(e.P[0][1] - from[1]) > pad) continue;
      let c = 0, b = null; for (let k = 1; k < e.P.length; k++) {
        const p = e.P[k - 1], q = e.P[k], dx = (q[0] - p[0]) * KX, dy = (q[1] - p[1]) * KY, l = dx * dx + dy * dy, f = l ? Math.max(0, Math.min(1, ((from[0] - p[0]) * KX * dx + (from[1] - p[1]) * KY * dy) / l)) : 0, x = [p[0] + f * (q[0] - p[0]), p[1] + f * (q[1] - p[1])], d = dist(from, x);
        if (!b || d < b.d) b = { d, k, x, at: c + f * Math.sqrt(l) }; c += Math.sqrt(l);
      }
      if (b.d < max) near.push({ i, ...b });
    }
    return near.sort((a, b) => a.d - b.d).slice(0, n);
  }
  // Minutes of driving from where you are to every junction on the trail map, and how much switched-off land that crosses.
  reach(net, o, from) {
    const g = this.build(net, o); let best = null, most = 0;
    for (const s of this.snap(g, from)) {
      const r = this.flood(g, s, false, null); let c = 0; for (const x of r.D) if (x < Infinity) c++; if (c > most) { most = c; best = { r, s }; } if (c > g.pos.length * .5) break;
    }
    if (!best) return null; const { r, s } = best, n = g.pos.length, min = new Float64Array(n).fill(Infinity), land = new Float64Array(n), pave = new Float64Array(n), e0 = g.E[s.i], done = new Uint8Array(n);
    const walk = v => { const st = []; while (!done[v] && r.by[v] >= 0) { st.push(v); const e = g.E[r.by[v]]; v = e.a === v ? e.b : e.a; } if (!done[v]) { done[v] = 1; if (r.by[v] === -2) min[v] = e0.t * (v === e0.b ? 1 - s.at / Math.max(1, e0.L) : s.at / Math.max(1, e0.L)); } while (st.length) { const u = st.pop(), e = g.E[r.by[u]], p = e.a === u ? e.b : e.a; min[u] = min[p] + e.t; land[u] = land[p] + (e.land ? e.L : 0); pave[u] = pave[p] + (e.paved ? e.L : 0); done[u] = 1; } };
    const m = new Float64Array(net.pos.length).fill(Infinity), l = new Float64Array(net.pos.length), v2 = new Float64Array(net.pos.length);
    net.pos.forEach((p, i) => { const v = g.ids.get(nk(p)); if (v === undefined || r.D[v] === Infinity) return; walk(v); m[i] = min[v]; l[i] = land[v]; v2[i] = pave[v]; }); return { min: m, land: l, paved: v2 };
  }
  // Straight to any spot on the map. dirt: the quickest way that is at least 80% dirt, or the least pavement within reason when nothing is. quick: less picky about pavement.
  nav(net, o, from, to) {
    const g = this.build(net, { ...o, nav: true, state: true }), S = this.snap(g, from), T = this.snap(g, to, 2500, 60); if (!S.length) return { fail: 'start' }; if (!T.length) return { fail: 'end' };
    let s = null, near = null; const go = pave => {
      for (const e of g.E) e.m = e.paved ? miles(e.L) * (o.vehicle === 'bike' && e.busy > 1 ? Math.max(25, pave * 3) : pave) + e.t : e.t * e.slow;
      if (!s) { let most = -1; for (const x of S.slice(0, 8)) { const { D } = this.flood(g, x, false, null); let c = 0; for (const d of D) if (d < Infinity) c++; if (c > most * 1.5) { most = c; s = x; } if (c > g.pos.length * .4) break; } }
      const { D, by } = this.flood(g, s, false, null); let b = null; if (near === null) { const t = T.find(t => D[g.E[t.i].a] < Infinity || !g.E[t.i].ow && D[g.E[t.i].b] < Infinity || t.i === s.i); if (!t) return null; near = t.d + 40; }
      for (const t of T) {   // as close to the spot as you can get, the same place for every version
        if (t.d > near) break;
        const e = g.E[t.i], f = t.at / Math.max(1, e.L), off = t.d / 15, w = [[D[e.a] + e.m * f, e.a]]; if (!e.ow) w.push([D[e.b] + e.m * (1 - f), e.b]); if (t.i === s.i && (t.at >= s.at || !e.ow)) w.push([e.m * Math.abs(t.at - s.at) / Math.max(1, e.L), -1]);
        for (const [c, v] of w) if (c + off < (b ? b.c : Infinity)) b = { c: c + off, v, t };
      }
      return b && this.join(g, s, b.t, b.v, by);
    };
    const all = [o.vehicle === 'bike' ? 2 : 0, 6, 12, 25].map(go); if (!all[0]) return { fail: 'none' }; const quick = all.reduce((a, b) => b.minutes < a.minutes - .5 ? b : a), share = w => 1 - w.paved / w.L;
    let dirt = all.find(w => share(w) >= .8); if (!dirt) { dirt = all[0]; for (const w of all.slice(1)) if (dirt.paved - w.paved > 320 && w.minutes - dirt.minutes < 6 * miles(dirt.paved - w.paved) + 2) dirt = w; }
    return { dirt, quick };
  }
  // For each loose end of a drawn trail: the closest road or trail within 500 m that this vehicle can use, unless a highway is in between.
  // Returns [{ j: 0 start or 1 end, d, q: the spot to join, road, name }]; no q means nothing is close enough.
  gaps(net, o, t) {
    const hw = /motorway|trunk|link/, any = { ...o, state: true, priv: true, diff: 3 };
    return this.ends(net, o, t).flatMap((ok, j) => {
      if (ok) return []; const p = j ? t.P[t.P.length - 1] : t.P[0], b = { j, d: 500 }, far = e => { const q = e.P[0], pad = e.L / KX + .006; return Math.abs(q[0] - p[0]) > pad || Math.abs(q[1] - p[1]) > pad; };
      for (const e of net.edges) { if (e.id === t.id || e.k === 'F' || e.k === 'R' || e.yard || !usable(e, e.src === 'Y' ? { ...any, diff: 4 } : any) || far(e)) continue; const c = onLine(e.P, p); if (c.d < b.d) Object.assign(b, { d: c.d, q: c.x, road: false, name: e.n }); }
      for (const e of this.edges) { if (hw.test(e.h) || far(e)) continue; const c = onLine(e.P, p); if (c.d < b.d) Object.assign(b, { d: c.d, q: c.x, road: true, name: '' }); }
      if (b.q) { b.q = [+b.q[0].toFixed(5), +b.q[1].toFixed(5)]; const seg = [p, b.q]; if (this.edges.some(e => (e.h === 'motorway' || e.h === 'trunk') && !far(e) && weld(seg, [e], () => true, 0, [0, 0]).at.length)) delete b.q; }
      return [b];
    });
  }
  // Does each end of a drawn trail reach a road or trail this vehicle can use? Returns [start, end].
  ends(net, o, t) {
    const g = this.build(net, { ...o, nav: true, state: true, priv: true });
    return [t.P[0], t.P[t.P.length - 1]].map(p => { const v = g.ids.get(nk([+p[0].toFixed(5), +p[1].toFixed(5)])); if (v === undefined) return false; const seen = new Map([[v, 0]]), st = [v]; while (st.length) { const u = st.pop(); for (const i of g.out[u].concat(g.into[u])) { const e = g.E[i], w = e.a === u ? e.b : e.a, c = seen.get(u) + e.L; if (!e.own && !e.tie) return true; if (c < 125 && !(seen.get(w) <= c)) { seen.set(w, c); st.push(w); } } } return false; });
  }
  join(g, s, t, v, by) {
    const S = g.E[s.i], T = g.E[t.i], cut = (e, a, b) => { const P = a <= b ? part(e.P, a, b) : part(e.P, b, a).reverse(); return P.length ? P : [t.x]; }, legs = [], add = (e, P, L, fwd) => legs.push({ P, L, t: e.t * L / Math.max(1, e.L), e, up: (fwd ? e.up : e.dn) * L / Math.max(1, e.L) });
    if (v < 0) add(S, cut(S, s.at, t.at), Math.abs(t.at - s.at), t.at >= s.at);
    else {
      add(T, v === T.a ? cut(T, 0, t.at) : cut(T, T.L, t.at), v === T.a ? t.at : T.L - t.at, v === T.a); let u = v, n = 0;
      while (by[u] >= 0 && n++ < 9000) { const e = g.E[by[u]], f = e.b === u; add(e, f ? e.P : e.P.slice().reverse(), e.L, f); u = f ? e.a : e.b; }
      add(S, cut(S, s.at, u === S.b ? S.L : 0), u === S.b ? S.L - s.at : s.at, u === S.b);
    }
    const P = [s.x], tm = [0], bits = [], land = { P: 0, S: 0 }; let L = 0, min = 0, paved = 0, long = 0, run = 0, up = 0, busy = 0, own = 0; const mine = new Set();
    for (const x of legs.reverse()) {
      const l = Math.max(.01, lineLen(x.P)); let q = P[P.length - 1], c = 0; if (!bits.length || bits[bits.length - 1].paved !== x.e.paved) bits.push({ paved: x.e.paved, P: [q] });
      for (const p of x.P) { const d = dist(q, p); c = Math.min(l, c + d); if (d < .5) continue; P.push(p); tm.push(min + x.t * c / l); bits[bits.length - 1].P.push(p); q = p; }
      L += x.L; min += x.t; up += x.up; if (x.e.paved) { paved += x.L; run += x.L; long = Math.max(long, run); if (x.e.busy > 1) busy += x.L; } else { if (x.L > 60) run = 0; if (x.e.own) { own += x.L; mine.add(x.e.own); } if (x.e.land) land[x.e.land] += x.L; }
    }
    return { P, tm, bits: bits.filter(b => b.P.length > 1), L, minutes: min, paved, busy, own, mine: [...mine], long, land, climb: up, off: t.d, from: s.d, end: t.x, forks: P.length > 2 ? forks(P, g.at) : [] };
  }
  // The fastest way from where you are to a real road, or to a given spot. Null if there is none.
  exit(net, o, from, to) {
    for (const tight of [false, true]) {
      const g = this.build(net, { ...o, tight }, true), t = to ? g.ids.get(nk(to)) ?? g.ids.get(nk([+to[0].toFixed(5), +to[1].toFixed(5)])) : null; if (t === undefined) continue;
      for (const s of this.snap(g, from, 3000)) {
        if (!to && s.d < 40 && g.E[s.i].paved && (g.road[g.E[s.i].a] || g.road[g.E[s.i].b])) return { on: true };
        const w = this.walk(g, s, to ? t : v => g.road[v], false); if (w) return { ...w, off: s.d, tight };
      }
    }
    return null;
  }
  // The way there and the way home. from: where you are, to: a spot on the network. Null if they don't connect.
  route(net, o, from, to) {
    const g = this.build(net, o), t = g.ids.get(nk([+to[0].toFixed(5), +to[1].toFixed(5)])) ?? g.ids.get(nk(to)); if (t === undefined) return null;
    for (const s of this.snap(g, from)) { const there = this.walk(g, s, t, false), home = there && this.walk(g, s, t, true); if (home) return { there, home, off: s.d }; }   // the nearest street might be cut off, so try a few
    return null;
  }
  flood(g, s, rev, stop) {
    const n = g.pos.length, D = new Float64Array(n).fill(Infinity), by = new Int32Array(n).fill(-1), h = new Heap(), e0 = g.E[s.i], f = s.at / Math.max(1, e0.L); let end = -1;
    // leaving the start point: forward to b, or back to a when it is not one-way (the other way round when heading home)
    const put = (v, c) => { if (c < D[v]) { D[v] = c; by[v] = -2; h.push(c, v); } }; if (!e0.ow || !rev) put(e0.b, e0.m * (1 - f)); if (!e0.ow || rev) put(e0.a, e0.m * f);
    while (h.a.length) { const [d, u] = h.pop(); if (d > D[u]) continue; if (stop?.(u)) { end = u; break; } for (const i of (rev ? g.into : g.out)[u]) { const e = g.E[i], v = e.a === u ? e.b : e.a, c = d + e.m; if (c < D[v]) { D[v] = c; by[v] = i; h.push(c, v); } } }
    return { D, by, end };
  }
  // t: a node, or a test for the first node that will do
  walk(g, s, t, rev) {
    const e0 = g.E[s.i], f = s.at / Math.max(1, e0.L), { by, end } = this.flood(g, s, rev, typeof t === 'function' ? t : u => u === t); if (end < 0) return null; t = end;
    const legs = []; let u = t, paved = 0, run = 0, long = 0, L = 0, min = 0, land = { P: 0, S: 0 }; while (by[u] >= 0) { const e = g.E[by[u]], v = e.a === u ? e.b : e.a; legs.push(e.b === u ? e.P : e.P.slice().reverse()); L += e.L; if (e.paved) { paved += e.L; run += e.L; long = Math.max(long, run); } else if (e.L > 60) run = 0; min += e.t; if (e.land) land[e.land] += e.L; u = v; }
    const stub = u === e0.b ? [s.x, ...e0.P.slice(s.k)] : [s.x, ...e0.P.slice(0, s.k).reverse()]; legs.push(stub); const sl = lineLen(stub); L += sl; min += e0.t * (u === e0.b ? 1 - f : f); if (e0.paved) { paved += sl; long = Math.max(long, run + sl); }
    let P = []; for (const q of legs.reverse()) for (const x of q) if (!P.length || dist(P[P.length - 1], x) > .5) P.push(x);
    if (rev) P.reverse(); return { P, L, minutes: min, paved, long, land, forks: forks(P, g.at) };
  }
}
