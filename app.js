import * as ML from './vendor/maplibre-gl.mjs';
import { Network, Streets, pick, wholeTrail, describe, dist, lineLen, miles, BOX, SPEED } from './graph.js';

const $ = s => document.querySelector(s), esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const KEY = 'caliche.v1';
const DEF = { opts: { vehicle: 'truck', minutes: 90, diff: 2, start: 'any', priv: false, state: false, paved: true, tight: false }, mine: [], over: {}, ridden: {}, rides: [], base: 'sat', hide: {}, land: false };
let S; try { S = { ...DEF, ...JSON.parse(localStorage.getItem(KEY) || '{}') }; S.opts = { ...DEF.opts, ...S.opts }; if (S.opts.start === 'gps') S.opts.start = 'here'; } catch { S = structuredClone(DEF); }
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch { toast('Your phone would not save that. Storage may be full.'); } };

const DIFF = ['', 'Easy', 'Medium', 'Hard', 'Extreme'], VEH = { truck: 'Bronco', sxs: 'Side-by-side', bike: 'Dirt bike' };
const COL = { T: '#ffd02e', G: '#ffffff', N: '#35d6ff', F: '#8ef27a', P: '#ff9ed0', S: '#9db8ff', X: '#ff3b2f', H: '#ffd02e', Y: '#c792ff' };
const CLASSES = [
  ['G', 'Dirt roads', 'Graded or county roads. Any vehicle.'],
  ['T', 'Two-track', 'Bronco, side-by-side or dirt bike.'],
  ['N', 'Narrow path', 'Dirt bike or foot. Too tight for the Bronco.'],
  ['F', 'Foot only', 'Hiking and bicycle trails. No motors.'],
  ['H', 'Found on satellite', 'Dashed. Yellow looks wide enough for the Bronco, light blue looks narrow. Not confirmed.'],
  ['P', 'Private land', 'Pink outline, on any color above.'],
  ['S', 'State trust land', 'Blue outline. Needs a state recreation permit.'],
  ['X', 'Closed to vehicles', 'Military, wilderness, wildlife refuge or research range.'],
  ['Y', 'My trails', 'Ones you drew or recorded.']
];
const CLOSED = { M: 'Military land. Closed to the public.', W: 'San Andres wildlife refuge. Closed to the public.', J: 'Jornada research range. Closed without permission.', X: 'Inside a wilderness area. No motor vehicles.', N: 'Marked as no motor vehicles.' };
const SRC = { O: 'OpenStreetMap', U: 'USGS trail data', B: 'BLM route data', C: 'US Census roads', S: 'traced from aerial photos', Y: 'you' };
const tight = e => e.k === 'T' && e.w === 1;   // tagged as a track, but narrow in the photos
const cls = e => e.src === 'Y' ? 'Y' : e.c ? 'X' : e.k === 'F' ? 'F' : e.k === 'R' ? 'R' : e.src === 'S' ? 'H' : tight(e) ? 'N' : e.k;
const shown = e => !S.hide[cls(e)] && !(e.pv && !e.c && S.hide[e.pv]);
const WIDE = ['', 'looks narrow in the photos', 'could be tight for a full-size vehicle', 'looks wide enough for a full-size vehicle'];
const ridden = e => S.ridden[e.key] || e.was?.some(k => S.ridden[k]);
const mi = m => { const v = miles(m); return (v < 10 ? v.toFixed(1) : Math.round(v)) + ' mi'; };
const dur = m => { m = Math.round(m / 5) * 5; const h = Math.floor(m / 60), r = m % 60; return (h ? h + ' h' : '') + (h && r ? ' ' : '') + (r || !h ? r + ' min' : ''); };

let streets = null, net, data, map, ride = null, sel = null, gps = null, follow = false, going = null, draw = null, watch = null, wake = null, puck = null, mode = '';

let tt; function toast(t) { const e = $('#toast'); e.textContent = t; e.hidden = false; clearTimeout(tt); tt = setTimeout(() => e.hidden = true, 3600); }
function open(html, m) { mode = m; $('#body').innerHTML = html; $('#sheet').hidden = false; $('#sheet').scrollTop = 0; }
function close() {
  if (mode === 'draw' && draw) { if (draw.P.length > 1 && !confirm('Throw away this trail?')) return; stopDraw(); }
  if (mode === 'trail') { sel = null; setSrc('sel', []); }
  if (mode === 'result' && !going) clearRide();
  $('#sheet').hidden = true; mode = '';
}
const fc = f => ({ type: 'FeatureCollection', features: f }), line = (c, p = {}) => ({ type: 'Feature', properties: p, geometry: { type: 'LineString', coordinates: c } }), point = (c, p = {}) => ({ type: 'Feature', properties: p, geometry: { type: 'Point', coordinates: c } });
const setSrc = (id, f) => map.getSource(id)?.setData(fc(f));

/* ---------- map ---------- */
const G = 'https://basemap.nationalmap.gov/arcgis/rest/services/', tile = n => [G + n + '/MapServer/tile/{z}/{y}/{x}'];
const w = (a, b, c) => ['interpolate', ['exponential', 1.5], ['zoom'], 9, a, 13, b, 17, c];
const colour = ['match', ['get', 'z'], ...Object.entries(COL).flat(), '#fff'];
function style() {
  const ras = (id, on) => ({ id, type: 'raster', source: id, layout: { visibility: on ? 'visible' : 'none' }, paint: { 'raster-fade-duration': 120 } });
  const solid = ['!', ['in', ['get', 'z'], ['literal', ['F', 'H', 'X', 'R']]]];
  const text = { 'text-font': ['Barlow'], 'text-letter-spacing': .01 }, halo = { 'text-color': '#fff', 'text-halo-color': '#1d1a16', 'text-halo-width': 1.6 };
  const round = { 'line-cap': 'round', 'line-join': 'round' };
  return {
    version: 8,
    sources: {
      sat: { type: 'raster', tiles: tile('USGSImageryOnly'), tileSize: 256, maxzoom: 16, attribution: 'Imagery and topo: USGS' },
      topo: { type: 'raster', tiles: tile('USGSTopo'), tileSize: 256, maxzoom: 16 },
      sharp: { type: 'raster', tiles: ['https://imagery.nationalmap.gov/arcgis/rest/services/USGSNAIPImagery/ImageServer/exportImage?bbox={bbox-epsg-3857}&bboxSR=3857&imageSR=3857&size=512,512&format=jpg&f=image'], tileSize: 512, minzoom: 15, maxzoom: 17 },
      land: { type: 'image', url: new URL('data/land.png', location.href).href, coordinates: [[BOX[0], BOX[3]], [BOX[2], BOX[3]], [BOX[2], BOX[1]], [BOX[0], BOX[1]]] },
      net: { type: 'geojson', data: fc([]), tolerance: .3, attribution: 'Trails © OpenStreetMap contributors, BLM, USGS, US Census' },
      pts: { type: 'geojson', data: fc(data.pts.map(p => point([p[2], p[3]], { k: p[0], n: p[1] }))) },
      sel: { type: 'geojson', data: fc([]) }, ride: { type: 'geojson', data: fc([]) }, draw: { type: 'geojson', data: fc([]) }, acc: { type: 'geojson', data: fc([]) }
    },
    layers: [
      { id: 'bg', type: 'background', paint: { 'background-color': '#b8a78c' } },
      ras('sat', S.base !== 'topo'), ras('topo', S.base === 'topo'), ras('sharp', S.base === 'sharp'),
      { id: 'land', type: 'raster', source: 'land', layout: { visibility: S.land ? 'visible' : 'none' }, paint: { 'raster-resampling': 'nearest', 'raster-opacity': .8 } },
      { id: 'acc', type: 'fill', source: 'acc', paint: { 'fill-color': '#1c7ed6', 'fill-opacity': .18 } },
      { id: 'sel', type: 'line', source: 'sel', layout: round, paint: { 'line-color': '#fff', 'line-width': w(7, 12, 20), 'line-opacity': .9 } },
      { id: 'case', type: 'line', source: 'net', layout: round, filter: ['!=', ['get', 'z'], 'R'], paint: { 'line-color': ['match', ['get', 'l'], 'P', '#ff5fb4', 'S', '#4f7dff', '#1d1a16'], 'line-opacity': ['match', ['get', 'l'], '', .7, .95], 'line-width': w(2.1, 5.6, 11) } },
      { id: 'net', type: 'line', source: 'net', layout: round, filter: solid, paint: { 'line-color': colour, 'line-width': w(.9, 2.8, 6.5) } },
      { id: 'foot', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'F'], paint: { 'line-color': COL.F, 'line-width': w(.9, 2.4, 5), 'line-dasharray': [1.2, 1.2] } },
      { id: 'found', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'H'], paint: { 'line-color': ['match', ['get', 'k'], 'N', COL.N, COL.T], 'line-width': w(1, 2.8, 6), 'line-dasharray': [2.6, 1.3] } },
      { id: 'closed', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'X'], paint: { 'line-color': COL.X, 'line-width': w(.8, 2.2, 5), 'line-dasharray': [2, 1.6] } },
      { id: 'ride-case', type: 'line', source: 'ride', layout: round, paint: { 'line-color': '#fff', 'line-width': w(7, 11, 18) } },
      { id: 'ride', type: 'line', source: 'ride', layout: round, paint: { 'line-color': ['match', ['get', 'leg'], 1, '#1c7ed6', '#e8480c'], 'line-width': w(4, 6.5, 11) } },
      { id: 'ride-dir', type: 'symbol', source: 'ride', filter: ['==', ['geometry-type'], 'LineString'], layout: { 'symbol-placement': 'line', 'symbol-spacing': 90, 'icon-image': 'arrow', 'icon-size': .5, 'icon-allow-overlap': true, 'icon-rotation-alignment': 'map' } },
      { id: 'ride-start', type: 'circle', source: 'ride', filter: ['==', ['geometry-type'], 'Point'], paint: { 'circle-radius': 9, 'circle-color': '#2b7a3d', 'circle-stroke-color': '#fff', 'circle-stroke-width': 3 } },
      { id: 'draw', type: 'line', source: 'draw', layout: round, filter: ['==', ['geometry-type'], 'LineString'], paint: { 'line-color': COL.Y, 'line-width': 5 } },
      { id: 'draw-p', type: 'circle', source: 'draw', filter: ['==', ['geometry-type'], 'Point'], paint: { 'circle-radius': 5.5, 'circle-color': '#fff', 'circle-stroke-color': '#6b2fb3', 'circle-stroke-width': 3 } },
      { id: 'gate', type: 'circle', source: 'pts', minzoom: 13.5, filter: ['==', ['get', 'k'], 'gate'], paint: { 'circle-radius': 5, 'circle-color': '#ff3b2f', 'circle-stroke-color': '#fff', 'circle-stroke-width': 2 } },
      { id: 'gate-t', type: 'symbol', source: 'pts', minzoom: 15, filter: ['==', ['get', 'k'], 'gate'], layout: { ...text, 'text-field': 'Gate', 'text-size': 12, 'text-offset': [0, 1.1] }, paint: halo },
      { id: 'names', type: 'symbol', source: 'net', minzoom: 12.5, filter: ['all', ['!=', ['get', 'n'], ''], ['!=', ['get', 'z'], 'R']], layout: { ...text, 'symbol-placement': 'line', 'symbol-spacing': 320, 'text-field': ['get', 'n'], 'text-size': 13.5 }, paint: halo },
      { id: 'fuel', type: 'symbol', source: 'pts', minzoom: 12, filter: ['==', ['get', 'k'], 'fuel'], layout: { ...text, 'text-field': ['concat', 'Gas: ', ['get', 'n']], 'text-size': 12 }, paint: { ...halo, 'text-color': '#ffe9a8' } },
      { id: 'peaks', type: 'symbol', source: 'pts', minzoom: 10.3, filter: ['in', ['get', 'k'], ['literal', ['peak', 'loc', 'cave', 'spring']]], layout: { ...text, 'text-field': ['case', ['==', ['get', 'k'], 'peak'], ['concat', '▲ ', ['get', 'n']], ['==', ['get', 'n'], ''], 'Spring', ['get', 'n']], 'text-size': 13 }, paint: halo },
      { id: 'towns', type: 'symbol', source: 'pts', filter: ['in', ['get', 'k'], ['literal', ['town', 'stage', 'race']]], layout: { ...text, 'text-field': ['get', 'n'], 'text-size': 15, 'symbol-sort-key': ['match', ['get', 'k'], 'stage', 0, 1] }, paint: { ...halo, 'text-color': ['match', ['get', 'k'], 'stage', '#ffd02e', '#fff'] } }
    ]
  };
}
function arrow() { const c = document.createElement('canvas'); c.width = c.height = 40; const x = c.getContext('2d'); x.strokeStyle = '#fff'; x.lineWidth = 7; x.lineCap = x.lineJoin = 'round'; x.beginPath(); x.moveTo(13, 8); x.lineTo(27, 20); x.lineTo(13, 32); x.stroke(); return x.getImageData(0, 0, 40, 40); }
function paintNet() {
  setSrc('net', net.edges.filter(e => !e.gone && e.k !== 'R' && shown(e)).map(e => line(e.P, { i: e.i, z: cls(e), k: tight(e) ? 'N' : e.k, l: e.c ? '' : e.pv, n: e.n })));
}
function rebuild() { net.rebuild(S.mine, S.over); paintNet(); }
const LV = { sat: b => b !== 'topo', topo: b => b === 'topo', sharp: b => b === 'sharp' };
function setBase(b) { S.base = b; save(); for (const k in LV) map.setLayoutProperty(k, 'visibility', LV[k](b) ? 'visible' : 'none'); }
const pad = () => { const wide = innerWidth >= 760, sh = $('#sheet').hidden ? 0 : $('#sheet').offsetHeight; return wide ? { left: 440, right: 80, top: 70, bottom: 50 } : { left: 34, right: 64, top: 90, bottom: Math.min(sh + 24, innerHeight * .68) }; };
function fit(P, max = 15.5) { let a = 180, b = 90, c = -180, d = -90; for (const p of P) { a = Math.min(a, p[0]); c = Math.max(c, p[0]); b = Math.min(b, p[1]); d = Math.max(d, p[1]); } follow = false; gpsBtn(); map.fitBounds([[a, b], [c, d]], { padding: pad(), maxZoom: max, duration: 700 }); }

/* ---------- places ---------- */
function near(p) {
  let b = null; const W = { peak: 1, loc: 1.1, town: 1.5, stage: .8, race: 1.2, cave: 1.2 };
  for (const q of data.pts) { const f = W[q[0]]; if (!f || !q[1]) continue; const d = dist(p, [q[2], q[3]]) * f; if (!b || d < b.d) b = { d, n: q[1] }; }
  return b ? b.n : 'Las Cruces';
}
function search() {
  const q = $('#q').value.trim().toLowerCase(), H = $('#hits'); if (q.length < 2) { H.hidden = true; return; }
  const got = new Map(), rank = n => { const s = n.toLowerCase(); return s === q ? 0 : s.startsWith(q) ? 1 : s.includes(' ' + q) ? 2 : 3; };
  for (const e of net.edges) if (e.n && e.k !== 'R' && !e.gone && e.n.toLowerCase().includes(q)) { const g = got.get('t' + e.n); if (g) g.L += e.L; else got.set('t' + e.n, { n: e.n, L: e.L, i: e.i }); }
  for (const p of data.pts) if (p[1] && p[0] !== 'gate' && p[1].toLowerCase().includes(q)) got.set('p' + p[1] + p[2], { n: p[1], p: [p[2], p[3]], k: { peak: 'Peak', fuel: 'Gas', town: 'Town', stage: 'Riding area', race: 'Track', spring: 'Spring', cave: 'Cave', loc: 'Place' }[p[0]] });
  const L = [...got.values()].sort((a, b) => rank(a.n) - rank(b.n) || (b.L || 0) - (a.L || 0)).slice(0, 9);
  H.innerHTML = L.length ? L.map((x, i) => `<button data-h="${i}">${esc(x.n)}<small>${x.p ? x.k : mi(x.L)}</small></button>`).join('') : '<p>Nothing by that name. Most trails out here have no name, so try a nearby peak or town.</p>';
  H.hidden = false;
  H.onclick = ev => { const b = ev.target.closest('[data-h]'); if (!b) return; const x = L[b.dataset.h]; H.hidden = true; $('#q').blur(); if (x.p) { follow = false; gpsBtn(); map.flyTo({ center: x.p, zoom: 13.5, duration: 900 }); } else showTrail(x.i, true); };
}

/* ---------- trail sheet ---------- */
function showTrail(i, zoom) {
  if (mode === 'result') clearRide();
  sel = i; const ids = wholeTrail(net, i), E = net.edges, e = E[i], L = ids.reduce((s, j) => s + E[j].L, 0), z = cls(e), mid = e.P[e.P.length >> 1];
  setSrc('sel', ids.map(j => line(E[j].P)));
  const wl = [0, 0, 0, 0]; for (const j of ids) wl[E[j].w] += E[j].L; const wide = e.c || !'TN'.includes(e.k) || wl[0] > L * .6 ? 0 : wl[1] > L * .3 ? 1 : wl[3] > wl[2] ? 3 : 2;   // judge by its tightest real stretch
  const who = e.c ? '' : { T: 'Bronco, side-by-side or dirt bike', G: 'Any vehicle', N: 'Dirt bike or foot', F: 'Foot or bicycle only', R: 'Paved road' }[wide === 1 ? 'N' : e.k];
  const lands = new Set(ids.map(j => E[j].pv)), rid = ids.every(j => ridden(E[j]));
  const note = e.c ? `<div class="note red">${CLOSED[e.c]} The ride picker never uses it.</div>` : (lands.has('P') ? '<div class="note">Part of this crosses private land.</div>' : '') + (lands.has('S') ? '<div class="note">Part of this is on state trust land, which needs a recreation permit.</div>' : '');
  open(`<h2>${esc(e.n || (e.src === 'S' ? 'Unmapped track' : e.k === 'F' ? 'Unnamed foot trail' : 'Unnamed trail'))}</h2>
    <p class="soft">Near ${esc(near(mid))}. ${esc(who)}${who && e.guess ? ' (my guess)' : ''}${who ? '.' : ''}${wide ? ' It ' + WIDE[wide] + '.' : ''}</p>
    <div class="nums"><div><b>${mi(L)}</b>long</div>${e.k === 'F' || e.c ? '' : `<div><b>${DIFF[e.d]}</b>${S.over[e.key]?.d ? 'you rated it' : 'estimated'}</div>`}</div>${note}
    ${e.c ? '' : `<div class="act">${e.k === 'F' ? '' : `<button class="btn${rid ? ' on' : ''}" data-a="ridden">${rid ? 'Ridden' : 'Mark as ridden'}</button><button class="btn" data-a="here">Find a ride here</button>`}<button class="btn" data-a="edit">Fix this trail</button></div>`}
    <div class="act"><a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${mid[1]},${mid[0]}&dirflg=d">Directions</a><a class="btn" target="_blank" rel="noopener" href="https://www.google.com/maps?t=k&z=17&q=${mid[1]},${mid[0]}">Google satellite</a></div>
    <p class="soft" style="margin-top:14px">Source: ${SRC[e.src]}.</p>`, 'trail');
  if (zoom) fit(ids.flatMap(j => E[j].P));
}
function editTrail() {
  const e = net.edges[sel], mine = e.src === 'Y';
  const seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  open(`<h2>Fix this trail</h2><p class="soft">Changes are saved on this phone and used when picking rides.</p>
    <h3>What fits on it?</h3>${seg('setk', e.k, [['T', 'Bronco'], ['N', 'Dirt bike'], ['F', 'Foot only']])}
    <h3>How hard is it?</h3>${seg('setd', e.d, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <div class="act"><button class="btn pri" data-a="editdone">Done</button><button class="btn bad" data-a="gone">${mine ? 'Delete my trail' : 'It isn’t really there'}</button></div>`, 'trail');
}
function override(p) { const e = net.edges[sel]; for (const j of wholeTrail(net, sel)) { const f = net.edges[j]; if (f.src === 'Y') { const t = S.mine.find(t => t.id === f.id); if (p.k) t.kind = p.k; if (p.d) t.d = p.d; } else S.over[f.key] = { ...S.over[f.key], ...p }; } save(); const at = e.P[0]; const key = e.key; rebuild(); const n = net.edges.find(f => f.key === key && f.P[0][0] === at[0]) || net.edges.find(f => f.key === key); sel = n ? n.i : null; }

/* ---------- picking a ride ---------- */
function rideSheet() {
  clearRide(); const o = S.opts, seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="opt" data-o="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  const tog = (k, t, s) => `<label class="row"><span>${t}<small>${s}</small></span><input type="checkbox" data-t="${k}" ${o[k] ? 'checked' : ''}></label>`;
  open(`<h2>Pick me a ride</h2>
    <h3>Riding</h3>${seg('vehicle', o.vehicle, Object.entries(VEH))}
    <h3>Time on the dirt</h3><div class="dur"><output id="dv">${dur(o.minutes)}</output><input type="range" id="dr" min="30" max="360" step="15" value="${o.minutes}" aria-label="Time on the dirt"></div>
    <h3>Up to this hard</h3>${seg('diff', o.diff, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <h3>Start</h3>${seg('start', o.start, [['here', 'From here'], ['any', 'Anywhere'], ['map', 'Map center']])}<p class="soft">${{ here: 'Routes you from where you are now to a trail nearby, then back.', any: 'Any trail on the map.', map: 'Trails around the middle of the map.' }[o.start]}</p>
    <div style="margin-top:16px">${tog('priv', 'Allow private land', 'Off: rides stay off trails that cross it.')}${tog('state', 'Allow state trust land', 'Legally needs a recreation permit.')}${o.vehicle === 'bike' ? '' : tog('tight', 'Allow narrow-looking trails', 'Off: skips tracks that look too tight in the photos.')}${o.vehicle === 'truck' ? tog('paved', 'Allow paved links', 'Only used when the dirt doesn’t connect.') : ''}</div>
    <div class="act"><button class="btn pri" data-a="roll">Find a ride</button></div>`, 'ride');
}
async function roll(from) {
  const o = S.opts, q = { ...o, from: null, radius: 0 };
  if (from) { q.from = from; q.radius = 1200; }
  else if (o.start === 'map') { q.from = map.getCenter().toArray(); q.radius = 9000; }
  else if (o.start === 'here') { if (!await findMe()) return; q.from = gps.p; q.radius = 14000; }
  const b = $('[data-a=roll]'); if (b) { b.disabled = true; b.textContent = 'Looking…'; } await new Promise(r => setTimeout(r, 30));
  const wider = from ? [5000] : o.start === 'here' ? [24000, 36000] : null, r = pick(net, q, wider);
  if (r.fail) {
    if (b) { b.disabled = false; b.textContent = 'Find a ride'; }
    return toast(r.fail === 'near' ? (o.start === 'here' && !from ? 'No trails that fit within about 20 miles of you. Try Anywhere.' : 'Nothing that fits starts here. Try a shorter ride, or allow private or state land.') : 'Could not build a ride that long with those settings. Try less time or a harder level.');
  }
  ride = r.ride; ride.from = from || null; ride.asked = o.minutes; if (o.start === 'here' && !from) {
    let best = null; const bad = w => w ? w.there.land.P + w.there.land.S + w.there.L * .1 : Infinity;   // prefer a ride you can reach without crossing land that is switched off
    for (let k = 0; k < 4; k++) {
      if (k) { const n = pick(net, q, wider); if (n.fail) continue; ride = n.ride; ride.from = null; ride.asked = o.minutes; } if (!await addWay(true)) { if (!streets) break; } if (!best || bad(ride.way) < bad(best.way)) best = ride; if (ride.way && ride.way.there.land.P + ride.way.there.land.S < 30) break; await new Promise(z => setTimeout(z, 0));
    }
    ride = best || ride; if (streets && !ride.way) toast('No street route from here to that trail. Use Directions instead.');
  } showRide();
}
async function findMe() {
  if (!gps) { toast('Finding you…'); try { await locate(true); } catch (e) { toast(e.message); return false; } $('#toast').hidden = true; }
  if (gps.p[0] < BOX[0] || gps.p[0] > BOX[2] || gps.p[1] < BOX[1] || gps.p[1] > BOX[3]) { toast('You are outside the mapped area.'); return false; } return true;
}
// the way from where you are to the trail, and back. Never saved or shared, so your home stays off files you send.
async function addWay(quiet) {
  try { streets ||= new Streets(await (await fetch('data/streets.json')).json()); } catch { toast('The street map didn’t load. Try again with signal.'); return false; }
  const w = streets.route(net, { ...S.opts, vehicle: ride.vehicle, diff: S.opts.diff }, gps.p, ride.P[0]); ride.way = w; if (!w && !quiet) toast('No street route from here to that trail. Use Directions instead.'); return !!w;
}
function clearRide() { ride = null; setSrc('ride', []); }
function drawRide() { const w = ride.way; setSrc('ride', [...(w ? [line(w.home.P, { leg: 1 }), line(w.there.P, { leg: 1 })] : []), line(ride.P, { leg: 0 }), point(ride.P[0])]); }
const rideName = r => r.name || `${r.repeat > .3 ? 'Out and back' : 'Loop'} near ${near(r.P[Math.floor(r.P.length / 2)])}`;
function showRide(keepView) {
  const r = ride, tot = r.byDiff.reduce((a, b) => a + b, 0) || 1, saved = S.rides.some(x => x.id === r.id && r.id);
  const s = r.P[0], notes = [];
  if (r.asked && r.minutes < r.asked * .8) notes.push(`Shorter than you asked. This is about as much as connects with these settings${r.vehicle === 'truck' ? '' : ' without riding on pavement'}.`);
  if (r.private > 30) notes.push(`${mi(r.private)} crosses private land.`);
  if (r.state > 30) notes.push(`${mi(r.state)} is on state trust land (permit needed).`);
  if (r.paved > 150) notes.push(`${mi(r.paved)} is on pavement.`);
  if (r.repeat > .12) notes.push(`About ${Math.round(r.repeat * 100)}% is ground you cover twice.`);
  const W = r.way, way = W ? `<p class="way"><i></i><span>From here to the trail is <b>${mi(W.there.L)}, about ${dur(Math.max(5, W.there.minutes))}</b>. Door to door, the whole trip is about ${dur(W.there.minutes + r.minutes + W.home.minutes)}.</span></p>` : '';
  if (W && W.there.land.P > 30) notes.push(`The way there crosses ${mi(W.there.land.P)} of private land. There may be a gate.`);
  if (W && W.there.land.S > 30) notes.push(`The way there crosses ${mi(W.there.land.S)} of state trust land (permit needed).`);
  if (W && r.vehicle !== 'truck' && W.there.paved > 300) notes.push(`${mi(W.there.paved)} of the way there is on streets, where a machine without a plate usually isn’t legal. You may want to trailer it.`);
  open(`<h2>${esc(rideName(r))}</h2><p class="soft">${VEH[r.vehicle]}. Starts near ${esc(near(s))}${r.names.length ? '. Takes in ' + esc(r.names.slice(0, 3).join(', ')) : ''}.</p>
    <div class="nums"><div><b>${mi(r.length)}</b>total</div><div><b>${dur(r.minutes)}</b>estimated</div></div>
    <div class="mix">${[1, 2, 3, 4].filter(d => r.byDiff[d] / tot > .005).map(d => `<i class="d${d}" style="flex:${r.byDiff[d]}"></i>`).join('')}</div>
    <div class="key">${[1, 2, 3, 4].filter(d => r.byDiff[d] / tot > .005).map(d => `<span><i class="d${d}"></i>${DIFF[d]} ${Math.max(1, Math.round(r.byDiff[d] / tot * 100))}%</span>`).join('')}</div>
    ${way}${notes.length ? `<div class="note">${notes.join(' ')}</div>` : ''}
    <div class="act"><button class="btn pri" data-a="go">Start this ride</button><button class="btn" data-a="again">Another one</button><button class="btn${saved ? ' on' : ''}" data-a="keep">${saved ? 'Saved' : 'Save'}</button></div>
    <div class="act">${W ? '' : '<button class="btn" data-a="way">Start from here</button>'}<a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${s[1]},${s[0]}&dirflg=d">Directions to start</a><button class="btn" data-a="gpx">Export GPX</button></div>
    <p class="soft" style="margin-top:14px">Time and difficulty are estimates from map data. Nobody has checked this route on the ground, so expect washouts and locked gates.</p>`, 'result');
  drawRide(); if (!keepView) requestAnimationFrame(() => { if (ride === r) fit(W ? r.P.concat(W.there.P) : r.P); });
}
function keep() {
  if (ride.id && S.rides.some(x => x.id === ride.id)) return toast('Already saved.');
  ride.id = 'r' + Date.now().toString(36); const { path, from, score, way, ...r } = ride; r.name = rideName(ride); r.P = r.P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]); S.rides.unshift(r); save(); showRide(true); toast('Ride saved.');
}
async function gpx(name, P) {
  const f = new File([`<?xml version="1.0" encoding="UTF-8"?>\n<gpx version="1.1" creator="Caliche" xmlns="http://www.topografix.com/GPX/1/1"><trk><name>${esc(name)}</name><trkseg>${P.map(p => `<trkpt lat="${p[1].toFixed(5)}" lon="${p[0].toFixed(5)}"/>`).join('')}</trkseg></trk></gpx>`], name.replace(/[^\w]+/g, '-').toLowerCase() + '.gpx', { type: 'application/gpx+xml' }); share(f);
}
async function share(f) {
  if (navigator.canShare?.({ files: [f] }) && matchMedia('(pointer:coarse)').matches) { try { await navigator.share({ files: [f] }); } catch (e) { if (e.name !== 'AbortError') toast('Could not share the file.'); } return; }
  const a = document.createElement('a'); a.href = URL.createObjectURL(f); a.download = f.name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 4000);
}

/* ---------- GPS ---------- */
function gpsBtn() { $('#b-gps').classList.toggle('on', follow); }
function locate(quiet) {
  return new Promise((ok, no) => {
    if (!navigator.geolocation) return no(new Error('This browser has no GPS access.'));
    let first = true; if (watch !== null) { if (gps) return ok(); navigator.geolocation.clearWatch(watch); }
    watch = navigator.geolocation.watchPosition(g => { onGps(g); if (first) { first = false; ok(); } }, e => {
      if (first) { first = false; navigator.geolocation.clearWatch(watch); watch = null; no(new Error(e.code === 1 ? 'Location is off for this site. Turn it on in your iPhone settings, then try again.' : 'No GPS fix yet. Try again with a clear view of the sky.')); }
    }, { enableHighAccuracy: true, maximumAge: 2000, timeout: 20000 });
  });
}
function onGps(g) {
  const c = g.coords, p = [c.longitude, c.latitude]; gps = { p, acc: c.accuracy, head: c.speed > 1 && c.heading >= 0 ? c.heading : null, t: Date.now() };
  if (!puck) { const el = document.createElement('div'); el.className = 'puck'; puck = new ML.Marker({ element: el, rotationAlignment: 'map' }).setLngLat(p).addTo(map); }
  puck.setLngLat(p); puck.getElement().classList.toggle('dir', gps.head !== null); puck.setRotation(gps.head || 0);
  const R = [], n = 40; for (let i = 0; i <= n; i++) R.push([p[0] + c.accuracy / 94100 * Math.cos(i / n * 6.2832), p[1] + c.accuracy / 110900 * Math.sin(i / n * 6.2832)]);
  setSrc('acc', c.accuracy > 15 ? [{ type: 'Feature', properties: {}, geometry: { type: 'Polygon', coordinates: [R] } }] : []);
  if (follow) map.easeTo({ center: p, bearing: going && gps.head !== null ? gps.head : map.getBearing(), duration: 700 });
  if (draw?.rec && c.accuracy < 60) { const l = draw.P[draw.P.length - 1]; if (!l || dist(l, p) > 8) { draw.P.push(p); paintDraw(); } }
  if (going) progress();
}
async function gpsTap() {
  if (follow) { follow = false; gpsBtn(); return; }
  try { if (!gps) toast('Finding you…'); await locate(); follow = true; gpsBtn(); map.easeTo({ center: gps.p, zoom: Math.max(map.getZoom(), 14), duration: 800 }); $('#toast').hidden = true; if (gps.p[0] < BOX[0] || gps.p[0] > BOX[2] || gps.p[1] < BOX[1] || gps.p[1] > BOX[3]) toast('You are outside the mapped area.'); } catch (e) { toast(e.message); }
}
async function awake(on) { try { if (on && 'wakeLock' in navigator) wake = await navigator.wakeLock.request('screen'); else if (!on) { wake?.release(); wake = null; } } catch { } }
document.addEventListener('visibilitychange', () => { if (!document.hidden && (going || draw?.rec)) awake(true); });

/* ---------- following a ride ---------- */
function startRide() {
  const W = ride.way, P = W ? [...W.there.P, ...ride.P, ...W.home.P] : ride.P, cum = [0]; for (let i = 1; i < P.length; i++) cum.push(cum[i - 1] + dist(P[i - 1], P[i]));
  const a = W ? cum[W.there.P.length] : 0, b = W ? cum[W.there.P.length + ride.P.length - 1] : Infinity; going = { P, cum, at: 0, r: ride, a, b }; $('#sheet').hidden = true; mode = ''; document.body.classList.add('riding'); $('#nav').hidden = false; $('#find').hidden = true; awake(true); progress();
  if (!follow) gpsTap(); else if (gps) map.easeTo({ center: gps.p, zoom: 15 });
}
function stopRide() { ride = going.r; going = null; awake(false); document.body.classList.remove('riding'); $('#nav').hidden = true; $('#find').hidden = false; map.easeTo({ bearing: 0 }); showRide(); }
function closest(P, cum, p, lo, hi) {
  let b = { d: Infinity, at: 0 };
  for (let i = 1; i < P.length; i++) {
    if (cum[i] < lo || cum[i - 1] > hi) continue; const a = P[i - 1], c = P[i], dx = (c[0] - a[0]) * 94100, dy = (c[1] - a[1]) * 110900, l = dx * dx + dy * dy, f = l ? Math.max(0, Math.min(1, ((p[0] - a[0]) * 94100 * dx + (p[1] - a[1]) * 110900 * dy) / l)) : 0;
    const d = dist(p, [a[0] + f * (c[0] - a[0]), a[1] + f * (c[1] - a[1])]); if (d < b.d) b = { d, at: cum[i - 1] + f * (cum[i] - cum[i - 1]) };
  }
  return b;
}
function progress() {
  const g = going, N = $('#nav'), tot = g.cum[g.cum.length - 1]; let big = mi(tot), txt = 'Waiting for GPS…', off = false;
  if (gps) {
    // stay on the stretch we were on, so a route that doubles back does not jump ahead
    let c = closest(g.P, g.cum, gps.p, g.at - 300, g.at + 900); if (c.d > 80) { const all = closest(g.P, g.cum, gps.p, 0, tot); if (all.d < c.d - 40) c = all; }
    if (c.d < 80) { g.at = c.at; g.on = true; const s = c.at < g.a ? 0 : c.at > g.b ? 2 : 1, left = [g.a, Math.min(g.b, tot), tot][s] - c.at; big = mi(left); txt = tot - c.at < 60 && c.at > tot / 2 ? 'You made it back.' : s === 0 ? 'to the trail' : s === 2 ? 'to get back' : 'left. On the route.'; }
    else { off = !!g.on; big = c.d > 600 ? mi(c.d) : Math.round(c.d * 3.281 / 10) * 10 + ' ft'; txt = g.on ? 'off the route' : 'to the route'; }
  }
  N.classList.toggle('off', off); N.innerHTML = `<b>${big}</b><span>${txt}</span><button data-a="stop">End</button>`;
}

/* ---------- drawing ---------- */
function startDraw() {
  if (ride) clearRide(); draw = { P: [], rec: false }; if (S.base === 'topo') setBase('sat'); drawSheet(); map.getCanvas().style.cursor = 'crosshair'; map.doubleClickZoom.disable();
}
function drawSheet() {
  open(`<h2>${draw.rec ? 'Recording' : 'Draw a trail'}</h2><p class="soft">${draw.rec ? 'Keep this screen open while you ride. An iPhone stops GPS for web apps when the screen locks.' : 'Tap along the track you see on the satellite view. Start or end on an existing trail to connect it.'}</p>
    <div class="nums"><div><b id="dl">0.0 mi</b>so far</div></div>
    <div class="act" style="margin-top:0">${draw.rec ? '' : '<button class="btn" data-a="undo">Undo</button><button class="btn" data-a="rec">Record with GPS</button>'}<button class="btn pri" data-a="drawn">${draw.rec ? 'Stop and save' : 'Save trail'}</button></div>`, 'draw'); paintDraw();
}
function paintDraw() { const P = draw.P; setSrc('draw', [...(P.length > 1 ? [line(P)] : []), ...(draw.rec ? P.slice(0, 1) : P).map(p => point(p))]); const l = $('#dl'); if (l) l.textContent = mi(lineLen(P)); }
function stopDraw() { if (draw?.rec) awake(false); draw = null; setSrc('draw', []); map.getCanvas().style.cursor = ''; map.doubleClickZoom.enable(); }
function nameDraw() {
  if (draw.P.length < 2) return toast(draw.rec ? 'Not enough GPS points yet.' : 'Tap at least two spots first.');
  if (draw.rec) { draw.rec = false; awake(false); } draw.kind ||= 'T'; draw.d ||= 2;
  const seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="dset" data-o="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  open(`<h2>Save this trail</h2><h3>Name</h3><input class="txt" id="dn" placeholder="Leave blank for “My trail”" value="${esc(draw.name || '')}" autocomplete="off">
    <h3>What fits on it?</h3>${seg('kind', draw.kind, [['T', 'Bronco'], ['N', 'Dirt bike'], ['F', 'Foot only']])}<h3>How hard is it?</h3>${seg('d', draw.d, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <div class="act"><button class="btn pri" data-a="dsave">Save trail</button></div>`, 'draw');
}
function saveDraw() {
  const P = draw.P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]).filter((p, i, a) => !i || p[0] !== a[i - 1][0] || p[1] !== a[i - 1][1]);
  if (P.length < 2) return toast('Those points are all in the same spot.');
  const t = { id: 'm' + Date.now().toString(36), name: $('#dn').value.trim() || 'My trail', kind: draw.kind, d: +draw.d, P }; S.mine.unshift(t); delete S.hide.Y; save(); stopDraw(); rebuild(); mode = ''; toast('Trail saved. The ride picker can use it now.'); showTrail(net.edges.find(e => e.id === t.id).i);
}

/* ---------- saved, layers ---------- */
function savedSheet() {
  if (!going) clearRide(); const it = (x, t, s, k) => `<div class="item"><button data-a="${k}" data-id="${x.id}">${esc(t)}<small>${s}</small></button><button class="del" data-a="del" data-id="${x.id}" aria-label="Delete ${esc(t)}"><svg viewBox="0 0 24 24"><path d="M5 7h14M10 7V4h4v3M7 7l1 13h8l1-13"/></svg></button></div>`;
  const rode = net.edges.reduce((s, e) => s + (ridden(e) ? e.L : 0), 0), all = net.edges.reduce((s, e) => s + (!e.c && e.k !== 'F' && e.k !== 'R' ? e.L : 0), 0);
  open(`<h2>Saved</h2><p class="soft">${rode ? `You’ve marked ${mi(rode)} ridden out of ${mi(all)} of dirt.` : `Mark trails as ridden and this keeps count, out of ${mi(all)} of dirt.`}</p>
    <h3>Rides</h3>${S.rides.length ? S.rides.map(r => it(r, r.name, `${mi(r.length)}, ${dur(r.minutes)}, ${VEH[r.vehicle]}`, 'openride')).join('') : '<p class="soft">No saved rides yet. Pick one and tap Save.</p>'}
    <h3>My trails</h3>${S.mine.length ? S.mine.map(t => it(t, t.name, `${mi(lineLen(t.P))}, ${DIFF[t.d]}`, 'openmine')).join('') : '<p class="soft">None yet. Use Draw to trace one or record it while you ride.</p>'}
    <h3>Backup</h3><p class="soft">Everything here lives only on this phone. Save a backup now and then.</p><div class="act" style="margin-top:8px"><button class="btn" data-a="backup">Save a backup</button><button class="btn" data-a="restore">Load a backup</button></div>`, 'saved');
}
function layerSheet() {
  const sum = {}; for (const e of net.edges) if (!e.gone) { sum[cls(e)] = (sum[cls(e)] || 0) + e.L; if (e.pv && !e.c && e.k !== 'R') sum[e.pv] = (sum[e.pv] || 0) + e.L; }
  const dash = { F: 'dotted', H: 'dashed', X: 'dashed' };
  open(`<h2>Map</h2><div class="seg" style="margin-top:10px">${[['sat', 'Satellite'], ['sharp', 'Sharper'], ['topo', 'Topo']].map(([k, t]) => `<button data-a="base" data-v="${k}" aria-pressed="${S.base === k}">${t}</button>`).join('')}</div>
    <p class="soft">Sharper loads extra-detailed photos when you zoom in. It’s slow, sometimes 15 seconds.</p>
    <label class="row" style="margin-top:8px"><span>Color in land ownership<small>Pink private, blue state trust, red restricted, green wilderness.</small></span><input type="checkbox" data-t="land" ${S.land ? 'checked' : ''}></label>
    <h3>Trails shown</h3>${CLASSES.filter(c => sum[c[0]]).map(([k, t, s]) => `<label class="row"><span class="sw"><i style="border-top-color:${COL[k]};border-top-style:${dash[k] || 'solid'}"></i></span><span>${t}, ${mi(sum[k])}<small>${s}</small></span><input type="checkbox" data-c="${k}" ${S.hide[k] ? '' : 'checked'}></label>`).join('')}
    <h3>No signal out there?</h3><p class="soft">Trails always work offline. Save the photos for the area on screen before you leave.</p><div class="act" style="margin-top:8px"><button class="btn" data-a="offline">Save this view offline</button></div>
    <h3>About the data</h3><p class="soft">Trails come from OpenStreetMap, BLM, USGS and the US Census. Vehicle type and difficulty are mostly guesses from the map tags and the slope. Width is measured from aerial photos on about a third of the trails, and can be wrong by a few feet. Dashed trails were traced from those photos and nobody has checked them on the ground. Land boundaries are BLM’s and can be off by a few hundred feet. BLM land inside the monument may allow only marked routes, so signs beat this map.</p>`, 'layers');
}
async function offline() {
  const b = map.getBounds(), src = S.base === 'topo' ? 'USGSTopo' : 'USGSImageryOnly', T = [], n = z => 2 ** z, X = (l, z) => Math.floor((l + 180) / 360 * n(z)), Y = (l, z) => Math.floor((1 - Math.asinh(Math.tan(l * Math.PI / 180)) / Math.PI) / 2 * n(z));
  for (let z = 9; z <= 16; z++) for (let x = X(b.getWest(), z); x <= X(b.getEast(), z); x++) for (let y = Y(b.getNorth(), z); y <= Y(b.getSouth(), z); y++) T.push(`${G}${src}/MapServer/tile/${z}/${y}/${x}`);
  if (T.length > 2500) return toast('That’s too big an area. Zoom in to about 10 miles across and try again.');
  if (!('caches' in window)) return toast('This browser can’t save maps offline.');
  const btn = $('[data-a=offline]'); btn.disabled = true; navigator.storage?.persist?.(); const c = await caches.open('caliche-tiles'); let done = 0, bad = 0;
  const work = async () => { while (T.length) { const u = T.pop(); try { if (!await c.match(u)) { const r = await fetch(u); if (r.ok) await c.put(u, r); else if (r.status !== 404) bad++; } } catch { bad++; } done++; if (done % 10 === 0) btn.textContent = `Saving, ${T.length} left`; } };
  await Promise.all(Array.from({ length: 6 }, work)); btn.disabled = false; btn.textContent = 'Save this view offline'; toast(bad ? `Saved, but ${bad} pictures failed. Try again to fill the gaps.` : 'Saved. This area works with no signal.');
}
async function restore(f) {
  try {
    const d = JSON.parse(await f.text()); if (d.app !== 'caliche') throw 0; const add = (a, b) => { const h = new Set(a.map(x => x.id)); return a.concat((b || []).filter(x => x && x.id && Array.isArray(x.P) && x.P.length > 1 && !h.has(x.id))); };
    S.mine = add(S.mine, d.mine); S.rides = add(S.rides, d.rides); S.over = { ...d.over, ...S.over }; S.ridden = { ...d.ridden, ...S.ridden }; save(); rebuild(); savedSheet(); toast('Backup loaded and added to what’s here.');
  } catch { toast('That file isn’t a Caliche backup.'); }
}

/* ---------- taps ---------- */
const ACT = {
  opt(b) { const o = b.dataset.o, v = b.dataset.v; S.opts[o] = o === 'diff' ? +v : v; save(); const t = $('#sheet').scrollTop; rideSheet(); $('#sheet').scrollTop = t; },
  roll() { roll(); }, again() { roll(ride.from); }, go: startRide, keep, stop: stopRide, gpx() { gpx(rideName(ride), ride.P); },
  ridden() { const ids = wholeTrail(net, sel), on = ids.every(j => ridden(net.edges[j])); for (const j of ids) { const e = net.edges[j]; if (on) { delete S.ridden[e.key]; for (const k of e.was || []) delete S.ridden[k]; } else S.ridden[e.key] = 1; } save(); showTrail(sel); },
  async way(b) { b.disabled = true; b.textContent = 'Finding the way…'; if (await findMe()) await addWay(); showRide(!ride.way); },
  here() { const e = net.edges[sel]; setSrc('sel', []); roll(e.P[0]); }, edit: editTrail, editdone() { sel === null ? close() : showTrail(sel); },
  setk(b) { override({ k: b.dataset.v }); editTrail(); }, setd(b) { override({ d: +b.dataset.v }); editTrail(); },
  gone() { const e = net.edges[sel]; if (e.src === 'Y') { if (!confirm('Delete this trail?')) return; S.mine = S.mine.filter(t => t.id !== e.id); save(); rebuild(); } else override({ gone: 1 }); mode = ''; sel = null; setSrc('sel', []); $('#sheet').hidden = true; toast(e.src === 'Y' ? 'Trail deleted.' : 'Hidden. The ride picker won’t use it.'); },
  undo() { draw.P.pop(); paintDraw(); }, async rec() { try { await locate(); } catch (e) { return toast(e.message); } draw.P = []; draw.rec = true; follow = true; gpsBtn(); awake(true); drawSheet(); map.easeTo({ center: gps.p, zoom: 15.5 }); }, drawn: nameDraw, dset(b) { draw.name = $('#dn').value; draw[b.dataset.o] = b.dataset.v; nameDraw(); }, dsave: saveDraw,
  openride(b) { ride = structuredClone(S.rides.find(r => r.id === b.dataset.id)); showRide(); }, openmine(b) { const e = net.edges.find(e => e.id === b.dataset.id); showTrail(e.i, true); },
  del(b) { if (!confirm('Delete this?')) return; S.rides = S.rides.filter(r => r.id !== b.dataset.id); const n = S.mine.length; S.mine = S.mine.filter(t => t.id !== b.dataset.id); save(); if (S.mine.length !== n) rebuild(); savedSheet(); },
  backup() { share(new File([JSON.stringify({ app: 'caliche', at: new Date().toISOString(), mine: S.mine, rides: S.rides, over: S.over, ridden: S.ridden })], 'caliche-backup.json', { type: 'application/json' })); }, restore() { $('#file').click(); },
  base(b) { setBase(b.dataset.v); const t = $('#sheet').scrollTop; layerSheet(); $('#sheet').scrollTop = t; }, offline
};
document.addEventListener('click', e => { const b = e.target.closest('[data-a]'); if (b && ACT[b.dataset.a]) ACT[b.dataset.a](b); });
$('#sheet').addEventListener('input', e => { if (e.target.id === 'dr') { S.opts.minutes = +e.target.value; $('#dv').textContent = dur(S.opts.minutes); save(); } });
$('#sheet').addEventListener('change', e => {
  const t = e.target; if (t.dataset.c) { t.checked ? delete S.hide[t.dataset.c] : S.hide[t.dataset.c] = 1; save(); paintNet(); }
  else if (t.dataset.t === 'land') { S.land = t.checked; save(); map.setLayoutProperty('land', 'visibility', S.land ? 'visible' : 'none'); }
  else if (t.dataset.t) { S.opts[t.dataset.t] = t.checked; save(); }
});
$('#file').onchange = e => { if (e.target.files[0]) restore(e.target.files[0]); e.target.value = ''; };
$('#x').onclick = close; $('#b-ride').onclick = rideSheet; $('#b-draw').onclick = startDraw; $('#b-saved').onclick = savedSheet; $('#b-gps').onclick = gpsTap;
$('#b-layers').onclick = () => { if (mode === 'draw') return toast('Finish or close your drawing first.'); if (mode === 'layers') return close(); if (sel !== null) { sel = null; setSrc('sel', []); } if (!going) clearRide(); layerSheet(); };
$('#b-north').onclick = () => map.easeTo({ bearing: 0, pitch: 0 }); $('#q').oninput = search; $('#q').onfocus = search;
$('#q').onkeydown = e => { if (e.key === 'Enter') $('#hits button')?.click(); };
document.addEventListener('keydown', e => { if (e.key === 'Escape' && mode) close(); });

(async () => {
  try { data = await (await fetch('data/trails.json')).json(); } catch { document.body.insertAdjacentHTML('beforeend', '<div class="note" style="position:fixed;inset:auto 16px 120px;z-index:9">The trail data didn’t load. Check your connection and reopen the app.</div>'); return; }
  net = new Network(data); net.rebuild(S.mine, S.over);
  await Promise.race([document.fonts.load('600 16px Barlow'), new Promise(r => setTimeout(r, 1500))]);
  map = new ML.Map({ container: 'map', style: style(), center: [-106.82, 32.32], zoom: innerWidth < 760 ? 9.6 : 10.3, minZoom: 8, maxZoom: 19, maxBounds: [[-108.2, 31.2], [-105.4, 33.5]], attributionControl: false, fadeDuration: 120 });
  map.addControl(new ML.AttributionControl({ compact: true }), 'bottom-right'); map.addControl(new ML.ScaleControl({ unit: 'imperial', maxWidth: 110 }), 'bottom-left');
  map.once('style.load', () => { map.addImage('arrow', arrow()); paintNet(); document.querySelector('.maplibregl-ctrl-attrib')?.classList.remove('maplibregl-compact-show'); });
  map.on('dragstart', () => { if (follow) { follow = false; gpsBtn(); } $('#hits').hidden = true; });
  map.on('rotate', () => { const b = map.getBearing(), n = $('#b-north'); n.hidden = Math.abs(b) < 1; n.firstElementChild.style.transform = `rotate(${-b}deg)`; });
  map.on('click', e => {
    $('#hits').hidden = true; $('#q').blur();
    if (draw) { if (!draw.rec && !$('#dn')) { draw.P.push(e.lngLat.toArray()); paintDraw(); } return; }
    if (going || mode === 'ride') return;
    const q = [e.point.x, e.point.y], f = map.queryRenderedFeatures([[q[0] - 16, q[1] - 16], [q[0] + 16, q[1] + 16]], { layers: ['net', 'foot', 'found', 'closed'] });
    const p = e.lngLat.toArray(); let b = null; for (const i of new Set(f.map(x => x.properties.i))) { const E = net.edges[i], c = [0]; for (let k = 1; k < E.P.length; k++) c.push(0); const d = closest(E.P, c, p, -1, 1).d; if (!b || d < b.d) b = { d, i }; }
    if (b) {
      showTrail(b.i); const top = innerWidth >= 760 ? innerHeight : innerHeight - $('#sheet').offsetHeight;
      if (q[1] > top - 40) map.panBy([0, q[1] - Math.max(130, top * .55)], { duration: 350 });   // keep the tapped trail above the sheet
    } else if (mode) close();
  });
  window.caliche = { map, get net() { return net; }, get ride() { return ride; }, get gps() { return gps; }, S };
  if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => { });
})();
