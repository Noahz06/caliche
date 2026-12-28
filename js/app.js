import * as ML from '../vendor/maplibre-gl.mjs';
import { Network, Streets, MOODS, choices, netForks, wholeTrail, detour, ranks, onLine, part, timeline, PACE, paceOf, learnPace, setPace, dist, lineLen, miles, BOX } from './graph.js';

const $ = s => document.querySelector(s), esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const KEY = 'caliche.v1';
const DEF = { opts: { vehicle: 'truck', minutes: 120, diff: 2, mood: 'explore', far: 'near', fresh: true, priv: false, state: false, paved: true, tight: false }, mine: [], over: {}, ridden: {}, rides: [], taste: { n: 0, curve: 0, hill: 0, view: 0, hard: 0 }, like: {}, pace: {}, blocks: [], gas: { left: null, k: 1, since: null, mi: 0, n: 0, low: 0 }, nav: { v: 'bike', way: 'dirt', priv: true }, mute: false, base: 'sat', hide: {}, land: false };
let S; try { S = { ...DEF, ...JSON.parse(localStorage.getItem(KEY) || '{}') }; S.opts = { ...DEF.opts, ...S.opts }; S.taste = { ...DEF.taste, ...S.taste }; S.gas = { ...DEF.gas, ...S.gas }; S.nav = { ...DEF.nav, ...S.nav }; delete S.opts.start; S.opts.center = false; } catch { S = structuredClone(DEF); }
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch { toast('Your phone would not save that. Storage may be full.'); } };

// Before version 10 a tap could mark trails as ridden. Those marks are cleared once, and only GPS adds new ones.
if (S.rv !== 1) { S.ridden = {}; S.rv = 1; save(); }
S.pace = setPace(S.pace);

const DIFF = ['', 'Easy', 'Medium', 'Hard', 'Extreme'], VEH = { truck: 'Bronco', bike: 'Dirt bike' };
for (const o of [S.opts, ...S.rides]) if (!VEH[o.vehicle]) o.vehicle = 'truck'; if (!VEH[S.nav.v]) S.nav.v = 'bike';   // side-by-side was removed in version 12
const COL = { T: '#ffd02e', G: '#ffffff', N: '#35d6ff', F: '#8ef27a', P: '#ff9ed0', S: '#9db8ff', X: '#ff3b2f', H: '#ffd02e', Y: '#c792ff' };
const CLASSES = [
  ['G', 'Dirt roads', 'Graded or county roads. Any vehicle.'],
  ['T', 'Two-track', 'Bronco or dirt bike.'],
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
const WIDE = ['', 'looks narrow in the photos', 'could be tight for a full-size vehicle', 'looks wide enough for a full-size vehicle', 'doesn’t show up in the aerial photos, so it may be faint, overgrown or gone'];
const ridden = e => S.ridden[e.key] || e.was?.some(k => S.ridden[k]);
const mi = m => { const v = miles(m); return (v < 10 ? v.toFixed(1) : Math.round(v)) + ' mi'; };
const dur = m => { m = Math.round(m / 5) * 5; const h = Math.floor(m / 60), r = m % 60; return (h ? h + ' h' : '') + (h && r ? ' ' : '') + (r || !h ? r + ' min' : ''); };

let streets = null, net, data, map, ride = null, picks = [], origin = null, lastFrom = null, lastPlace = '', rate = null, out = null, sel = null, gps = null, follow = false, going = null, roam = null, dest = null, draw = null, watch = null, wake = null, puck = null, mode = '';

let tt; function toast(t) { const e = $('#toast'); e.textContent = t; e.hidden = false; clearTimeout(tt); tt = setTimeout(() => e.hidden = true, 3600); }
function open(html, m) { if (m !== 'place' && m !== 'nav') setSrc('spot', []); mode = m; $('#sheet').classList.toggle('tall', m === 'ride'); $('#sheet').classList.toggle('res', m === 'result'); $('#sheet').classList.toggle('live', m === 'live'); $('#body').innerHTML = html; $('#sheet').hidden = false; $('#sheet').scrollTop = 0; }
function close() {
  if (mode === 'live') { if (draw) { if (!draw.P.length && !draw.parts.length) draw = null; else return nameDraw(); } else { waiting = null; drop(); liveAt = 0; clearRide(); } }
  if (mode === 'draw' && draw) { if (draw.P.length + draw.parts.length > 1 && !confirm('Throw away this trail?')) return; stopDraw(); }
  if (mode === 'trail') { sel = null; setSrc('sel', []); }
  if (mode === 'place' || mode === 'nav') setSrc('spot', []);
  if ((mode === 'result' || mode === 'rate' || mode === 'nav') && !going) clearRide();
  $('#sheet').hidden = true; mode = '';
}
const fc = f => ({ type: 'FeatureCollection', features: f }), line = (c, p = {}) => ({ type: 'Feature', properties: p, geometry: { type: 'LineString', coordinates: c } }), point = (c, p = {}) => ({ type: 'Feature', properties: p, geometry: { type: 'Point', coordinates: c } });
const setSrc = (id, f) => map.getSource(id)?.setData(fc(f));

/* ---------- map ---------- */
const G = 'https://basemap.nationalmap.gov/arcgis/rest/services/', tile = n => [G + n + '/MapServer/tile/{z}/{y}/{x}'];
const w = (a, b, c) => ['interpolate', ['exponential', 1.5], ['zoom'], 9, a, 13, b, 17, c];
const SHOW = [0, 10.9, 12.2], hid = e => map.getZoom() < SHOW[ranks(net)[e.i]] - .25;   // the zoom each rank shows from
const colour = ['match', ['get', 'z'], ...Object.entries(COL).flat(), '#fff'];
function style() {
  const ras = (id, on) => ({ id, type: 'raster', source: id, layout: { visibility: on ? 'visible' : 'none' }, paint: { 'raster-fade-duration': 120 } });
  const solid = ['!', ['in', ['get', 'z'], ['literal', ['F', 'H', 'X', 'R']]]];
  const text = { 'text-font': ['Barlow'], 'text-letter-spacing': .01 }, halo = { 'text-color': '#fff', 'text-halo-color': '#1d1a16', 'text-halo-width': 1.6 };
  const round = { 'line-cap': 'round', 'line-join': 'round' };
  // r is how soon a trail shows as you zoom in (see ranks)
  const soon = o => ['interpolate', ['linear'], ['zoom'], SHOW[1] - .5, ['match', ['get', 'r'], 0, o, 0], SHOW[1], ['match', ['get', 'r'], [0, 1], o, 0], SHOW[2] - .5, ['match', ['get', 'r'], [0, 1], o, 0], SHOW[2], o];
  return {
    version: 8,
    sources: {
      sat: { type: 'raster', tiles: tile('USGSImageryOnly'), tileSize: 256, maxzoom: 16, attribution: 'Imagery and topo: USGS' },
      topo: { type: 'raster', tiles: tile('USGSTopo'), tileSize: 256, maxzoom: 16 },
      sharp: { type: 'raster', tiles: ['https://imagery.nationalmap.gov/arcgis/rest/services/USGSNAIPImagery/ImageServer/exportImage?bbox={bbox-epsg-3857}&bboxSR=3857&imageSR=3857&size=512,512&format=jpg&f=image'], tileSize: 512, minzoom: 15, maxzoom: 17 },
      land: { type: 'image', url: new URL('data/land.png', location.href).href, coordinates: [[BOX[0], BOX[3]], [BOX[2], BOX[3]], [BOX[2], BOX[1]], [BOX[0], BOX[1]]] },
      net: { type: 'geojson', data: fc([]), tolerance: .3, attribution: 'Trails © OpenStreetMap contributors, BLM, USGS, US Census' },
      pts: { type: 'geojson', data: fc(data.pts.map((p, i) => point([p[2], p[3]], { k: p[0], n: p[1], i, o: p[4]?.t ? 0 : p[4]?.l === 'M' ? 2 : 1, x: 'MWJ'.includes(p[4]?.l || '-') }))) },
      sel: { type: 'geojson', data: fc([]) }, rode: { type: 'geojson', data: fc([]) }, blocks: { type: 'geojson', data: fc([]) }, spot: { type: 'geojson', data: fc([]) }, ride: { type: 'geojson', data: fc([]) }, draw: { type: 'geojson', data: fc([]) }, acc: { type: 'geojson', data: fc([]) }
    },
    layers: [
      { id: 'bg', type: 'background', paint: { 'background-color': '#b8a78c' } },
      ras('sat', S.base !== 'topo'), ras('topo', S.base === 'topo'), ras('sharp', S.base === 'sharp'),
      { id: 'land', type: 'raster', source: 'land', layout: { visibility: S.land ? 'visible' : 'none' }, paint: { 'raster-resampling': 'nearest', 'raster-opacity': .8 } },
      { id: 'acc', type: 'fill', source: 'acc', paint: { 'fill-color': '#1c7ed6', 'fill-opacity': .18 } },
      { id: 'sel', type: 'line', source: 'sel', layout: round, paint: { 'line-color': '#fff', 'line-width': w(7, 12, 20), 'line-opacity': .9 } },
      { id: 'rode', type: 'line', source: 'rode', layout: round, paint: { 'line-color': '#2dff7a', 'line-opacity': .6, 'line-width': w(5, 11, 20) } },
      { id: 'case', type: 'line', source: 'net', layout: round, filter: ['!=', ['get', 'z'], 'R'], paint: { 'line-color': ['match', ['get', 'l'], 'P', '#ff5fb4', 'S', '#4f7dff', '#1d1a16'], 'line-opacity': soon(['match', ['get', 'l'], '', .7, .95]), 'line-width': w(2.1, 5.6, 11) } },
      { id: 'net', type: 'line', source: 'net', layout: round, filter: solid, paint: { 'line-opacity': soon(1), 'line-color': colour, 'line-width': w(.9, 2.8, 6.5) } },
      { id: 'foot', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'F'], paint: { 'line-opacity': soon(1), 'line-color': COL.F, 'line-width': w(.9, 2.4, 5), 'line-dasharray': [1.2, 1.2] } },
      { id: 'found', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'H'], paint: { 'line-opacity': soon(1), 'line-color': ['match', ['get', 'k'], 'N', COL.N, COL.T], 'line-width': w(1, 2.8, 6), 'line-dasharray': [2.6, 1.3] } },
      { id: 'closed', type: 'line', source: 'net', filter: ['==', ['get', 'z'], 'X'], paint: { 'line-opacity': soon(1), 'line-color': COL.X, 'line-width': w(.8, 2.2, 5), 'line-dasharray': [2, 1.6] } },
      { id: 'ride-other', type: 'line', source: 'ride', layout: round, filter: ['==', ['get', 'leg'], 2], paint: { 'line-color': '#ffb48f', 'line-opacity': .75, 'line-width': w(2.5, 4.5, 8) } },
      { id: 'ride-case', type: 'line', source: 'ride', filter: ['!=', ['get', 'leg'], 2], layout: round, paint: { 'line-color': '#fff', 'line-width': w(7, 11, 18) } },
      { id: 'ride', type: 'line', source: 'ride', filter: ['!=', ['get', 'leg'], 2], layout: round, paint: { 'line-color': ['match', ['get', 'leg'], 1, '#1c7ed6', '#e8480c'], 'line-width': w(4, 6.5, 11) } },
      { id: 'ride-dir', type: 'symbol', source: 'ride', filter: ['all', ['==', ['geometry-type'], 'LineString'], ['!=', ['get', 'leg'], 2]], layout: { 'symbol-placement': 'line', 'symbol-spacing': 90, 'icon-image': 'arrow', 'icon-size': .5, 'icon-allow-overlap': true, 'icon-rotation-alignment': 'map' } },
      { id: 'ride-start', type: 'circle', source: 'ride', filter: ['==', ['geometry-type'], 'Point'], paint: { 'circle-radius': 9, 'circle-color': '#2b7a3d', 'circle-stroke-color': '#fff', 'circle-stroke-width': 3 } },
      { id: 'draw', type: 'line', source: 'draw', layout: round, filter: ['==', ['geometry-type'], 'LineString'], paint: { 'line-color': COL.Y, 'line-width': 5 } },
      { id: 'draw-p', type: 'circle', source: 'draw', filter: ['==', ['geometry-type'], 'Point'], paint: { 'circle-radius': 5.5, 'circle-color': '#fff', 'circle-stroke-color': '#6b2fb3', 'circle-stroke-width': 3 } },
      { id: 'gate', type: 'circle', source: 'pts', minzoom: 13.5, filter: ['==', ['get', 'k'], 'gate'], paint: { 'circle-radius': 5, 'circle-color': '#ff3b2f', 'circle-stroke-color': '#fff', 'circle-stroke-width': 2 } },
      { id: 'gate-t', type: 'symbol', source: 'pts', minzoom: 15, filter: ['==', ['get', 'k'], 'gate'], layout: { ...text, 'text-field': 'Gate', 'text-size': 12, 'text-offset': [0, 1.1] }, paint: halo },
      { id: 'names', type: 'symbol', source: 'net', minzoom: 12.5, filter: ['all', ['!=', ['get', 'n'], ''], ['!=', ['get', 'z'], 'R']], layout: { ...text, 'symbol-placement': 'line', 'symbol-spacing': 320, 'text-field': ['get', 'n'], 'text-size': 13.5 }, paint: halo },
      { id: 'fuel', type: 'symbol', source: 'pts', minzoom: 12, filter: ['==', ['get', 'k'], 'fuel'], layout: { ...text, 'text-field': ['concat', 'Gas: ', ['get', 'n']], 'text-size': 12 }, paint: { ...halo, 'text-color': '#ffe9a8' } },
      { id: 'peaks', type: 'symbol', source: 'pts', minzoom: 10.3, filter: ['in', ['get', 'k'], ['literal', ['loc', 'spring']]], layout: { ...text, 'text-field': ['case', ['==', ['get', 'n'], ''], 'Spring', ['get', 'n']], 'text-size': 13 }, paint: halo },
      { id: 'spot', type: 'circle', source: 'spot', paint: { 'circle-radius': 19, 'circle-color': '#fff', 'circle-opacity': .3, 'circle-stroke-color': '#fff', 'circle-stroke-width': 3 } },
      place('pits', 'mn', ['pit'], 13.5, 16, .36), place('digs', 'mn', ['dig', 'open'], 12.3, 13.8, .46), place('mines', 'mn', ['mine'], 11, 12.3, .62), place('pk', 'pk', ['peak'], 10.3, 10.3, .6), place('cv', 'cv', ['cave'], 9.8, 11, .66),
      { id: 'blocks', type: 'symbol', source: 'blocks', layout: { 'icon-image': 'no', 'icon-size': ['interpolate', ['linear'], ['zoom'], 9, .3, 14, .6], 'icon-allow-overlap': true } },
      { id: 'towns', type: 'symbol', source: 'pts', filter: ['in', ['get', 'k'], ['literal', ['town', 'stage', 'race']]], layout: { ...text, 'text-field': ['get', 'n'], 'text-size': 15, 'symbol-sort-key': ['match', ['get', 'k'], 'stage', 0, 1] }, paint: { ...halo, 'text-color': ['match', ['get', 'k'], 'stage', '#ffd02e', '#fff'] } }
    ]
  };
}
// peaks, caves and mines: an icon from zoom z, its name from zoom t. Faded on land that is closed to the public.
const PLACES = { pk: ['Peaks', ['pk']], cv: ['Caves', ['cv']], mn: ['Old mines', ['mines', 'digs', 'pits']] };
const place = (id, icon, kinds, z, t, size) => ({ id, type: 'symbol', source: 'pts', minzoom: z, filter: ['in', ['get', 'k'], ['literal', kinds]], layout: { visibility: S.hide[icon] ? 'none' : 'visible', 'icon-image': icon, 'icon-size': ['interpolate', ['linear'], ['zoom'], 10.5, size * .55, 14, size], 'icon-allow-overlap': id === 'pits' ? false : ['step', ['zoom'], false, 12.8, true], 'icon-padding': 0, 'symbol-sort-key': ['get', 'o'], 'text-font': ['Barlow'], 'text-field': ['step', ['zoom'], '', t, ['get', 'n']], 'text-size': 13, 'text-anchor': 'top', 'text-offset': [0, .85], 'text-optional': true }, paint: { 'text-color': '#fff', 'text-halo-color': '#1d1a16', 'text-halo-width': 1.6, 'icon-opacity': ['case', ['get', 'x'], .5, 1], 'text-opacity': ['case', ['get', 'x'], .65, 1] } });
const showPlaces = () => { for (const k in PLACES) for (const l of PLACES[k][1]) map.setLayoutProperty(l, 'visibility', S.hide[k] ? 'none' : 'visible'); };
function badge(k) {
  if (k === 'no') { const c = document.createElement('canvas'); c.width = c.height = 80; const x = c.getContext('2d'); x.beginPath(); x.arc(40, 40, 33, 0, 7); x.fillStyle = '#d3210c'; x.fill(); x.strokeStyle = '#fff'; x.lineWidth = 6; x.stroke(); x.fillStyle = '#fff'; x.fillRect(21, 33, 38, 14); return x.getImageData(0, 0, 80, 80); }
  const c = document.createElement('canvas'); c.width = c.height = 80; const x = c.getContext('2d'); x.lineCap = x.lineJoin = 'round';
  if (k === 'pk') { x.beginPath(); x.moveTo(40, 12); x.lineTo(70, 64); x.lineTo(10, 64); x.closePath(); x.fillStyle = '#fff'; x.strokeStyle = '#1d1a16'; x.lineWidth = 7; x.stroke(); x.fill(); x.beginPath(); x.moveTo(40, 12); x.lineTo(70, 64); x.lineTo(43, 64); x.lineTo(35, 44); x.closePath(); x.fillStyle = '#b9b0a1'; x.fill(); return x.getImageData(0, 0, 80, 80); }
  x.beginPath(); x.arc(40, 40, 33, 0, 7); x.fillStyle = k === 'cv' ? '#5b3f8c' : '#7a3b12'; x.fill(); x.strokeStyle = '#fff'; x.lineWidth = 6; x.stroke();
  if (k === 'cv') { x.fillStyle = '#fff'; x.beginPath(); x.moveTo(18, 56); x.lineTo(24, 34); x.lineTo(38, 20); x.lineTo(54, 28); x.lineTo(62, 56); x.closePath(); x.fill(); x.fillStyle = '#1d1a16'; x.beginPath(); x.moveTo(31, 56); x.lineTo(31, 46); x.arc(40, 46, 9, Math.PI, 0); x.lineTo(49, 56); x.closePath(); x.fill(); }
  else for (const m of [1, -1]) { x.save(); x.translate(40, 41); x.scale(m, 1); x.rotate(.785); x.lineWidth = 6; x.strokeStyle = '#fff'; x.beginPath(); x.moveTo(0, -17); x.lineTo(0, 22); x.stroke(); x.beginPath(); x.moveTo(-14, -11); x.quadraticCurveTo(0, -23, 14, -11); x.stroke(); x.restore(); }
  return x.getImageData(0, 0, 80, 80);
}
function arrow() { const c = document.createElement('canvas'); c.width = c.height = 40; const x = c.getContext('2d'); x.strokeStyle = '#fff'; x.lineWidth = 7; x.lineCap = x.lineJoin = 'round'; x.beginPath(); x.moveTo(13, 8); x.lineTo(27, 20); x.lineTo(13, 32); x.stroke(); return x.getImageData(0, 0, 40, 40); }
function paintNet() {
  const R = ranks(net); setSrc('net', net.edges.filter(e => !e.gone && e.k !== 'R' && shown(e)).map(e => line(e.P, { i: e.i, z: cls(e), k: tight(e) ? 'N' : e.k, l: e.c ? '' : e.pv, n: e.n, r: ridden(e) ? 0 : R[e.i] }))); paintRode(); setSrc('blocks', S.blocks.map((b, i) => point(b.p, { i })));
}
const paintRode = () => setSrc('rode', net.edges.filter(e => !e.gone && ridden(e)).map(e => line(e.P)));
function rebuild() { net.rebuild(S.mine, S.over, S.blocks); cells = null; cover.clear(); pend.clear(); from = null; moved = 0; lastHit = null; paintNet(); }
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
  for (const p of data.pts) if (p[1] && !['gate', 'open', 'pit'].includes(p[0]) && p[1].toLowerCase().includes(q)) got.set('p' + p[1] + p[2], { n: p[1], p: [p[2], p[3]], k: { peak: 'Peak', fuel: 'Gas', town: 'Town', stage: 'Riding area', race: 'Track', spring: 'Spring', cave: 'Cave', loc: 'Place', mine: 'Old mine', dig: 'Prospect' }[p[0]], i: 'peak cave mine dig'.includes(p[0]) ? data.pts.indexOf(p) : -1 });
  const L = [...got.values()].sort((a, b) => rank(a.n) - rank(b.n) || (b.L || 0) - (a.L || 0)).slice(0, 9);
  H.innerHTML = L.length ? L.map((x, i) => `<button data-h="${i}">${esc(x.n)}<small>${x.p ? x.k : mi(x.L)}</small></button>`).join('') : '<p>Nothing by that name. Most trails out here have no name, so try a nearby peak or town.</p>';
  H.hidden = false;
  H.onclick = ev => { const b = ev.target.closest('[data-h]'); if (!b) return; const x = L[b.dataset.h]; H.hidden = true; $('#q').blur(); if (x.p) { follow = false; gpsBtn(); if (x.i >= 0) return showPlace(x.i, true); showSpot(x.p, x.n, x.k); map.flyTo({ center: x.p, zoom: 13.5, duration: 900, padding: { bottom: 160 } }); } else showTrail(x.i, true); };
}

/* ---------- a spot you tapped ---------- */
function showSpot(p, name, kind) {
  if (mode === 'result' || mode === 'nav') clearRide(); if (sel !== null) { sel = null; setSrc('sel', []); }
  dest = { p, name: name || 'the spot you picked' };
  open(`<h2>${esc(name || 'Go here?')}</h2><p class="soft">${name ? esc(kind) + '.' : `Near ${esc(near(p))}.`}</p><div class="act"><button class="btn pri" data-a="goto">Take me there</button><a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${p[1]},${p[0]}&dirflg=d">Apple Maps</a><a class="btn" target="_blank" rel="noopener" href="https://www.google.com/maps?t=k&z=17&q=${p[1]},${p[0]}">Google satellite</a></div>`, 'place'); setSrc('spot', [point(p)]);
}

/* ---------- place sheet ---------- */
const list = L => L.length > 1 ? L.slice(0, -1).join(', ') + ' and ' + L[L.length - 1] : L[0] || '';
function showPlace(i, zoom) {
  if (mode === 'result' || mode === 'nav') clearRide(); if (sel !== null) { sel = null; setSrc('sel', []); }
  const [k, n, lon, lat, f = {}] = data.pts[i], p = [lon, lat], shut = 'MWJ'.includes(f.l || '-'), dug = 'mine dig open pit'.includes(k), say = [];
  // the closest trail you could ride to it
  let b = null; if (!shut) for (const e of net.edges) { if (e.gone || e.c || !'TGN'.includes(e.k)) continue; const q = e.P[0], pad = e.L / 94100 + (b ? b.d / 94100 : .2); if (Math.abs(q[0] - lon) > pad || Math.abs(q[1] - lat) > pad) continue; const d = closest(e.P, lengths(e.P), p, 0, Infinity).d; if (!b || d < b.d) b = { d, e }; }
  if (f.e) say.push(`About ${f.e.toLocaleString()} ft high, ${(Math.round((f.e - 3900) / 100) * 100).toLocaleString()} ft above town.`);
  if (f.m) say.push(`${k === 'mine' ? 'They dug' : 'They were looking for'} ${list(f.m.split(', '))}.`); if (f.n2) say.push(`The old topo map calls it the ${f.n2}.`);
  if (f.w) say.push(`The ${f.y} USGS map shows ${list(f.w.split(', '))} here.`);
  if (b) say.push(b.d < 60 ? `You can ride right to it${b.e.k === 'N' ? ' on a dirt bike' : ''}.` : `${b.e.k === 'N' ? 'On a dirt bike you' : 'You'} can ride to about ${feet(b.d)} away, in a straight line.`);
  const warn = [shut ? CLOSED[f.l] : f.l === 'X' ? 'Inside a wilderness area. You can walk in, but no motors.' : f.l === 'P' ? 'On private land.' : f.l === 'S' ? 'On state trust land, which needs a recreation permit.' : '', dug ? (k === 'pit' ? 'Watch for open holes.' : 'Stay out of the tunnels and shafts. They cave in, and the air can be bad.') : k === 'cave' ? 'Leave everything where it is. Old sites and bones are protected by law.' : ''].filter(Boolean).join(' ');
  open(`<h2>${esc(n)}</h2><p class="soft">${{ peak: 'Peak', cave: 'Cave', mine: 'Old mine', dig: 'Prospect, dug to look for ore', open: 'From an old topo map', pit: 'From an old topo map' }[k]}</p>
    ${f.t ? `<p>${esc(f.t)} <a class="lnk" target="_blank" rel="noopener" href="${esc(f.u)}">${esc(f.s)}</a></p>` : ''}${say.length ? `<p>${say.join(' ')}</p>` : ''}${warn ? `<div class="note${shut ? ' red' : ''}">${warn}</div>` : ''}
    <div class="act">${!shut && b && b.d < 2500 ? '<button class="btn pri" data-a="goto">Take me there</button>' : ''}${!shut && b && b.d < 5000 ? `<button class="btn" data-a="nearplace" data-v="${i}">Find a ride near here</button>` : ''}${shut ? '' : `<a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${lat},${lon}&dirflg=d">Apple Maps</a>`}<a class="btn" target="_blank" rel="noopener" href="https://www.google.com/maps?t=k&z=17&q=${lat},${lon}">Google satellite</a></div>
    ${f.a ? '<p class="soft" style="margin-top:14px">From USGS mine records. The spot can be off by a few hundred yards.</p>' : ''}`, 'place'); dest = { p, name: n };
  setSrc('spot', [point(p)]); if (zoom) fit([[lon - .006, lat - .006], [lon + .006, lat + .006]], 14.5);
}

/* ---------- trail sheet ---------- */
function showTrail(i, zoom, at) {
  if (mode === 'result' || mode === 'nav') clearRide();
  sel = i; const ids = wholeTrail(net, i), E = net.edges, e = E[i], L = ids.reduce((s, j) => s + E[j].L, 0), z = cls(e), mid = e.P[e.P.length >> 1];
  setSrc('sel', ids.map(j => line(E[j].P)));
  const wl = [0, 0, 0, 0, 0]; for (const j of ids) wl[E[j].w] += E[j].L; const wide = e.c ? 0 : wl[4] > L * .5 ? 4 : !'TN'.includes(e.k) || wl[0] > L * .6 ? 0 : wl[1] > L * .3 ? 1 : wl[3] > wl[2] ? 3 : 2;   // judge by its tightest real stretch
  const who = e.c ? '' : { T: 'Bronco or dirt bike', G: 'Any vehicle', N: 'Dirt bike or foot', F: 'Foot or bicycle only', R: 'Paved road' }[wide === 1 ? 'N' : e.k];
  const lands = new Set(ids.map(j => E[j].pv)), rid = ids.every(j => ridden(E[j]));
  const note = e.c ? `<div class="note red">${CLOSED[e.c]} The ride picker never uses it.</div>` : (lands.has('P') ? '<div class="note">Part of this crosses private land.</div>' : '') + (lands.has('S') ? '<div class="note">Part of this is on state trust land, which needs a recreation permit.</div>' : '');
  const B = S.blocks.filter(b => ids.some(j => E[j].bid === b.id));
  open(`<h2>${esc(e.n || (e.src === 'S' ? 'Unmapped track' : e.k === 'F' ? 'Unnamed foot trail' : 'Unnamed trail'))}</h2>
    <p class="soft">Near ${esc(near(mid))}. ${esc(who)}${who && e.guess ? ' (my guess)' : ''}${who ? '.' : ''}${wide ? ' It ' + WIDE[wide] + '.' : ''}</p>
    <div class="nums"><div><b>${mi(L)}</b>long</div>${e.k === 'F' || e.c ? '' : `<div><b>${DIFF[e.d]}</b>${S.over[e.key]?.d ? 'you rated it' : 'estimated'}</div>`}</div>${note}${B.map(b => `<div class="note red">You marked ${WHY[b.why][1]} here on ${day(b.t)}. <button class="lnk" data-a="unblock" data-id="${b.id}">It’s open now</button></div>`).join('')}
    ${e.c ? '' : `<div class="act">${e.k === 'F' ? '' : `<button class="btn pri" data-a="goto">Take me there</button><button class="btn" data-a="here">Find a ride here</button>${rid ? '<button class="btn" data-a="ridden">I haven’t ridden this</button>' : ''}`}<button class="btn" data-a="edit">Fix this trail</button></div>`}
    <div class="act"><a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${mid[1]},${mid[0]}&dirflg=d">Apple Maps</a><a class="btn" target="_blank" rel="noopener" href="https://www.google.com/maps?t=k&z=17&q=${mid[1]},${mid[0]}">Google satellite</a></div>
    <p class="soft" style="margin-top:14px">Source: ${SRC[e.src]}.</p>`, 'trail'); if (e.src === 'Y') linked(e, joined); joined = ''; if (!dest || at || sel !== dest.i) dest = { p: onLine(e.P, at || mid).x || mid, name: e.n || 'that trail', i };
  if (zoom) fit(ids.flatMap(j => E[j].P));
}
// On one of your own trails: say whether routes can get onto it, and circle an end that doesn't reach anything.
const vehOf = t => t.kind === 'N' ? 'bike' : S.nav.v, gapsOf = t => t.kind === 'F' ? [] : streets.gaps(net, { ...S.opts, vehicle: vehOf(t) }, t);
function joinUp(t, G) { for (const g of G) if (g.q) g.j ? t.P.push(g.q) : t.P.unshift(g.q); save(); rebuild(); }
let joined = '';
async function linked(e, did) {
  const t = S.mine.find(t => t.id === e.id), P = $('#body .soft'); if (!t || !P) return; const add = h => { if (P.isConnected) P.insertAdjacentHTML('afterend', `<div class="note">${h}</div>`); };
  if (e.k === 'F') return add('Marked foot only, so routes won’t use it. Change that with Fix this trail.'); if (!await loadStreets() || !P.isConnected) return; await new Promise(r => setTimeout(r, 20));
  const G = gapsOf(t), can = G.filter(g => g.q), to = g => g.road ? 'the closest road' : g.name && g.name !== 'My trail' ? esc(g.name) : 'the closest trail', hi = did ? `I joined ${did} to the map for you. ` : ''; if (!P.isConnected) return;
  add(hi + (!G.length ? 'Both ends connect, so routes can use it.' : `<b>${G.length > 1 ? 'Neither end connects' : 'One end doesn’t connect'}, so routes can’t go through it.</b> ${can.length ? can.map(g => `${G.length > 1 ? g.j ? 'The last end' : 'The first end' : 'The circled end'} is ${feet(g.d)} from ${to(g)}.`).join(' ') : 'There’s no road or trail close enough to join.'}`));
  if (can.length) { P.nextElementSibling.insertAdjacentHTML('afterend', `<div class="act"><button class="btn pri" data-a="joinup" data-id="${t.id}">Connect it</button></div>`); } if (G.length) setSrc('spot', G.map(g => point(g.j ? t.P[t.P.length - 1] : t.P[0])));
}
const WHY = { gate: ['Locked gate', 'a locked gate'], wash: ['Washed out', 'a washout'], tight: ['Too tight', 'a spot too tight to fit'], sign: ['Private or no entry', 'a no-entry sign'], gone: ['Trail ends', 'the end of the trail'] };
const day = t => new Date(t).toLocaleDateString('en-US', { month: 'short', day: 'numeric' });
function stuck() {
  if (mode === 'draw') return toast('Finish or close your drawing first.');
  open(`<h2>What’s stopping you?</h2><p class="soft">${going?.on ? 'I’ll mark the spot just ahead of you, then find a way around.' : 'I’ll mark the trail where you are now.'}</p><div class="stuck">${Object.entries(WHY).map(([k, v]) => `<button data-a="block" data-v="${k}">${v[0]}</button>`).join('')}</div>`, 'stuck');
}
function block(why) {
  const g = going; if (!gps || Date.now() - gps.t > 60000) return toast('Waiting for GPS. Try again in a moment.');
  let p = null; const sure = g?.on && !g.lost; if (sure) { const P = part(g.P, g.at, g.at + 25); p = P[P.length - 1]; } p ||= gps.p;
  let b = null; for (const e of net.edges) { if (e.gone || e.c || e.k === 'R' || e.k === 'F') continue; const q = e.P[0], pad = e.L / 94100 + .002; if (Math.abs(q[0] - p[0]) > pad || Math.abs(q[1] - p[1]) > pad) continue; const c = onLine(e.P, p); if (c.d < (sure ? 12 : 60) && (!b || c.d < b.d)) b = c; }
  if (!b) return toast(g?.on ? 'That spot is a road or isn’t on the trail map, so I can’t mark it. Tap Way out for another way.' : 'You’re not on a trail I know, so there’s nothing to mark.');
  p = b.x.map(x => +x.toFixed(5)); S.blocks.push({ id: 'b' + Date.now().toString(36), p, why, v: why === 'tight' ? g?.v || roam?.v || S.opts.vehicle : 'bike', t: Date.now() }); save(); rebuild(); $('#sheet').hidden = true; mode = '';
  if (g?.nav) return reroute('Marked.', 'Marked, but I can’t find another way there. Go back the way you came, or tap Way out.'); if (g?.out) { toast('Marked. Finding another way out…'); return wayOut(); } if (!g?.r || !g.on) return toast('Marked. Rides won’t go through there anymore.');
  around(p);
}
// Rejoin the ride past the blockage, or go back to where it started. Skipping part of the ride costs something, but less than the time it takes to ride it.
function around(p) {
  const g = going, r = g.r, cum = g.cum, a = g.i0, z = g.i1; let last = g.at; for (let i = Math.max(1, a); i <= z; i++) if (cum[i] > g.at && onLine([g.P[i - 1], g.P[i]], p).d < 12) last = cum[i];
  const T = [], span = Math.max(1, cum[z] - cum[a]); for (let i = a; i <= z; i++) { if (i < z && cum[i] < last + 5) continue; const v = net.ids.get(g.P[i][0].toFixed(5) + ',' + g.P[i][1].toFixed(5)); if (v !== undefined) T.push([v, .7 * g.legs[1] * Math.max(0, cum[i] - g.at) / span, i]); }
  const here = part(g.P, g.at, g.at + 1)[0] || gps.p, o = { ...S.opts, vehicle: r.vehicle, diff: Math.max(S.opts.diff, r.byDiff?.[4] ? 4 : r.byDiff?.[3] ? 3 : 2), priv: S.opts.priv || r.private > 30, state: S.opts.state || r.state > 30, paved: true, tight: S.opts.tight };
  let d = detour(net, o, here, T), loose = false; if (!d) { d = detour(net, { ...o, priv: true, state: true, diff: 4 }, here, T); loose = !!d; }
  if (!d) { say('Marked. I can’t find a way around. Tap way out.'); return toast('Marked, but I can’t find a way around. Go back the way you came, or tap Way out.'); }
  const rest = g.P.slice(d.tag, z + 1), P = d.P.concat(rest.slice(1)), end = d.tag === z, H = g.homeP || [];
  const turns = netForks(net, P).concat((g.homeT || []).map(x => ({ i: x.i + P.length, t: x.t }))), left = d.minutes + g.legs[1] * (cum[z] - cum[d.tag]) / span;
  const t = end ? `No way around, so this takes you back to where the ride started, ${spoken(d.L)}.` : `New way around. ${spoken(d.L)} until you’re back on the ride.`;
  setSrc('ride', [...(H.length ? [line(H, { leg: 1 })] : []), line(P, { leg: 0 })]);
  begin({ P: P.concat(H), r, turns, i0: 0, i1: P.length - 1, legs: [0, left, g.legs[2]], done: g.done, homeP: H, homeT: g.homeT }, t); toast(t + (loose ? ' It may cross private or state land, or rougher trail than you picked.' : ''));
}
function editTrail() {
  const e = net.edges[sel], mine = e.src === 'Y';
  const seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  open(`<h2>Fix this trail</h2><p class="soft">Changes are saved on this phone and used when picking rides.</p>
    <h3>What fits on it?</h3>${seg('setk', e.k, [['T', 'Bronco'], ['N', 'Dirt bike'], ['F', 'Foot only']])}
    <h3>How hard is it?</h3>${seg('setd', e.d, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <div class="act"><button class="btn pri" data-a="editdone">Done</button>${net.edges[sel].k === 'F' || net.edges[sel].c || wholeTrail(net, sel).every(j => ridden(net.edges[j])) ? '' : '<button class="btn" data-a="ridden">I’ve ridden this before</button>'}<button class="btn bad" data-a="gone">${mine ? 'Delete my trail' : 'It isn’t really there'}</button></div>`, 'trail');
}
function override(p) { const e = net.edges[sel]; for (const j of wholeTrail(net, sel)) { const f = net.edges[j]; if (f.src === 'Y') { const t = S.mine.find(t => t.id === f.id); if (p.k) t.kind = p.k; if (p.d) t.d = p.d; } else S.over[f.key] = { ...S.over[f.key], ...p }; } save(); const at = e.P[0]; const key = e.key; rebuild(); const n = net.edges.find(f => f.key === key && f.P[0][0] === at[0]) || net.edges.find(f => f.key === key); sel = n ? n.i : null; }

/* ---------- picking a ride ---------- */
const FAR = { near: ['Near', 'Under 20 minutes from you.', [[0, 20], [0, 35], [0, 70]]], mid: ['Medium', '20 to 45 minutes from you.', [[20, 45], [10, 60], [0, 90]]], far: ['Far', 'Over 45 minutes from you. Make a day of it.', [[45, 999], [25, 999], [0, 999]]], any: ['Anywhere', 'Any trail on the map. Doesn’t need your location.'] };
function rideSheet() {
  clearRide(); const o = S.opts, more = $('#more')?.open, seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="opt" data-o="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  const tog = (k, t, s) => `<label class="row"><span>${t}<small>${s}</small></span><input type="checkbox" data-t="${k}" ${o[k] ? 'checked' : ''}></label>`;
  open(`<h2>Pick me a ride</h2>
    <h3>What are you feeling?</h3><div class="moods">${Object.entries(MOODS).map(([k, m]) => `<button data-a="mood" data-v="${k}" aria-pressed="${o.mood === k}">${m.t}</button>`).join('')}</div><p class="soft">${MOODS[o.mood].s}</p>
    <h3>How far will you drive?</h3>${seg('far', o.far, Object.entries(FAR).map(([k, f]) => [k, f[0]]))}<p class="soft">${o.center && o.far !== 'any' ? FAR[o.far][1].replace('you', 'the middle of the map') : FAR[o.far][1]}</p>
    <h3>Riding</h3>${seg('vehicle', o.vehicle, Object.entries(VEH))}${o.vehicle === 'bike' ? '<p class="soft">Stays off pavement as much as it can, on the ride and on the way there.</p>' : ''}
    <h3>Time on the dirt</h3><div class="dur"><output id="dv">${dur(o.minutes)}</output><input type="range" id="dr" min="30" max="360" step="15" value="${o.minutes}" aria-label="Time on the dirt"></div>
    <div style="margin-top:10px">${tog('fresh', 'Somewhere new', 'Favors trails you haven’t ridden.')}</div>
    <details id="more" ${more ? 'open' : ''}><summary>More options</summary>
    <h3>Up to this hard</h3>${seg('diff', o.diff, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <div style="margin-top:14px">${tog('priv', 'Allow private land', 'Off: rides stay off trails that cross it.')}${tog('state', 'Allow state trust land', 'Legally needs a recreation permit.')}${o.vehicle === 'bike' ? '' : tog('tight', 'Allow narrow-looking trails', 'Off: skips tracks that look too tight in the photos.')}${o.vehicle === 'truck' ? tog('paved', 'Allow paved links', 'Only used when the dirt doesn’t connect.') : ''}${tog('center', 'Measure from the middle of the map', 'Instead of from where you are.')}</div></details>
    <div class="act stick"><button class="btn pri" data-a="roll">Find rides</button></div>`, 'ride');
}
const rideOpts = () => ({ ...S.opts, taste: S.taste, like: S.like, rode: Uint8Array.from(net.edges, e => ridden(e) ? 1 : 0) });
const loadStreets = async () => { try { streets ||= new Streets(await (await fetch('data/streets.json')).json()); return true; } catch { toast('The street map didn’t load. Try again with signal.'); return false; } };
async function roll(from, again, place) {
  const o = S.opts, q = rideOpts(), b = $('[data-a=roll]') || $('[data-a=again]'), was = b?.textContent; let plans = [{}], home = null; q.avoid = again ? picks : [];
  if (place) q.goal = from; if (!from || place) q.access = net.access();   // start on a real road, unless you picked the exact trail to start on
  if (from) plans = place ? [{ from, radius: 5000 }, { from, radius: 12000 }] : [{ from, radius: 1200 }, { from, radius: 5000 }];
  else if (o.far !== 'any') {
    if (o.center) home = map.getCenter().toArray(); else { if (!await findMe()) return; home = gps.p; }
  }
  if (b) { b.disabled = true; b.textContent = 'Looking…'; } await new Promise(r => setTimeout(r, 30));
  const stop = t => { if (b) { b.disabled = false; b.textContent = was; } if (t) toast(t); };
  if (home) { if (!await loadStreets()) return stop(); q.drive = streets.reach(net, q, home); if (!q.drive) return stop('No road on the map near there. Try Anywhere.'); plans = [...FAR[o.far][2], ...(o.vehicle === 'bike' && o.far !== 'far' ? [[0, 999]] : [])].map(band => ({ band })); }   // staying on dirt can take a bike longer than the distance asked for
  const r = choices(net, q, plans);
  if (r.fail) return stop(r.fail === 'near' ? (place ? `No ride that fits goes near ${place}. Try more time, or allow private or state land.` : from ? 'Nothing that fits starts here. Try a shorter ride, or allow private or state land.' : 'No trails that fit are that far from you. Try another distance.') : 'Couldn’t build a ride like that. Try less time, another distance or a harder level.');
  const [lo, hi] = home ? FAR[o.far][2][0] : [], nid = x => net.ids.get(x.P[0].map(c => c.toFixed(5)).join(',')), missed = home && r.rides.some(x => q.drive.min[nid(x)] < lo || q.drive.min[nid(x)] > hi);
  const state = missed && !q.state && !!choices(net, { ...q, state: true, avoid: [] }, [{ band: [lo, hi] }], 1).rides?.[0].from;   // would state land have helped?
  picks = r.rides; origin = home; lastFrom = from || null; lastPlace = place || ''; const seen = {};
  for (const x of picks) { x.asked = o.minutes; x.mood = o.mood; if (place) x.by = [place, closest(x.P, lengths(x.P), from, 0, Infinity).d]; x.state1 = state; if (home) x.drive = q.drive.min[nid(x)]; const n = rideName(x); (seen[n] ||= []).push(x); }
  for (const L of Object.values(seen)) if (L.length > 1) L.forEach((x, i) => x.title = rideName(x) + (x.names[0] && L.every(y => y === x || y.names[0] !== x.names[0]) ? ' by ' + x.names[0] : ' ' + (i + 1)));
  ride = picks[0]; way(ride); showRide();
}
async function findMe() {
  if (!gps) { toast('Finding you…'); try { await locate(true); } catch (e) { toast(e.message + (mode === 'ride' ? ' Or pick Anywhere.' : '')); return false; } $('#toast').hidden = true; }
  if (gps.p[0] < BOX[0] || gps.p[0] > BOX[2] || gps.p[1] < BOX[1] || gps.p[1] > BOX[3]) { toast('You are outside the mapped area.'); return false; } return true;
}
// the way from where you are to the trail, and back. Never saved or shared, so your home stays off files you send.
function way(r) {
  if (!origin || !streets || r.way) return r.way; const o = { ...S.opts, vehicle: r.vehicle }; r.way = streets.route(net, o, origin, r.P[0]);
  if (r.way && r.vehicle === 'bike' && !o.state && r.way.there.paved > 1600) { const b = streets.route(net, { ...o, state: true }, origin, r.P[0]); r.less = b && r.way.there.paved - b.there.paved > 1600 ? b.there.paved : null; } else r.less = null;   // would state land save a lot of pavement?
  return r.way;
}
function clearRide() { ride = null; picks = []; setSrc('ride', []); }
function drawRide() { const w = ride.way; setSrc('ride', [...picks.filter(r => r !== ride).map(r => line(r.P, { leg: 2 })), ...(w ? [line(w.home.P, { leg: 1 }), line(w.there.P, { leg: 1 })] : []), line(ride.P, { leg: 0 }), point(ride.P[0])]); }
const rideName = r => r.name || r.title || `${r.repeat > .3 ? 'Out and back' : 'Loop'} near ${near(r.P[Math.floor(r.P.length / 2)])}`;
function tags(r) {
  if (r.curve === undefined) return ''; const tot = r.byDiff.reduce((a, b) => a + b, 0) || 1, T = [];
  if (r.curve >= 5.8) T.push('Twisty'); else if (r.curve < 3) T.push('Mostly straight'); if (r.hill >= 5.8) T.push('Hilly'); if (r.view >= 6.5) T.push('Big views'); if ((r.byDiff[3] + r.byDiff[4]) / tot > .25) T.push('Rough'); else if (r.byDiff[1] / tot > .85) T.push('Easy going'); if (r.repeat < .12) T.push('Full loop'); if (r.fresh > .8 && Object.keys(S.ridden).length) T.push('New to you');
  return `<p class="tags">${T.map(t => `<span>${t}</span>`).join('')}</p>`;
}
// Where it starts, in words. r.from is [meters of dirt road from a main road, road name], or null when no road goes to the start.
const startAt = r => { const [m, n] = r.from || []; return !r.from ? 'Starts near ' + esc(near(r.P[0])) : m < 160 ? `Starts right off ${n ? esc(n) : 'the road'}, near ${esc(near(r.P[0]))}` : `Starts on ${n ? esc(n) : 'a back road'}, ${mi(m)} from the nearest main road`; };
const card = r => `<article class="card"><h2>${esc(rideName(r))}</h2>
  <p class="soft">${VEH[r.vehicle]}. ${startAt(r)}${r.drive !== undefined ? `. ${dur(Math.max(5, r.drive))} ${r.vehicle === 'bike' ? 'ride' : 'drive'} to get there` : ''}${r.names.length ? '. Takes in ' + esc(r.names.slice(0, 2).join(' and ')) : ''}.</p>
  <div class="nums">${r.fun ? `<div class="fun"><b>${r.fun.toFixed(1)}</b>fun score</div>` : ''}<div><b>${mi(r.length)}</b>total</div><div><b>${dur(r.minutes)}</b>on the trail</div></div>${tags(r)}</article>`;
function showRide(keepView) {
  if (!picks.includes(ride)) picks = [ride]; const many = picks.length > 1;
  open(`<div class="cards${many ? ' many' : ''}">${picks.map(card).join('')}</div>${many ? `<div class="dots">${picks.map((r, i) => `<button data-a="dot" data-v="${i}" aria-label="Ride ${i + 1} of ${picks.length}"></button>`).join('')}<span id="nth"></span></div>` : ''}<div id="rd"></div>`, 'result');
  const C = $('.cards'), step = () => C.children.length > 1 ? C.children[1].offsetLeft - C.children[0].offsetLeft : 1; C.scrollLeft = picks.indexOf(ride) * step(); let t;
  C.onscroll = () => { clearTimeout(t); t = setTimeout(() => { const r = picks[Math.max(0, Math.min(picks.length - 1, Math.round(C.scrollLeft / step())))]; if (mode === 'result' && r && r !== ride) { ride = r; way(r); detail(); } }, 90); };
  detail(keepView);
}
function detail(keepView) {
  const r = ride, tot = r.byDiff.reduce((a, b) => a + b, 0) || 1, saved = S.rides.some(x => x.id === r.id && r.id), s = r.P[0], notes = [], W = r.way, trip = W ? W.there.minutes + r.minutes + W.home.minutes : r.minutes;
  const band = !lastFrom && r.drive !== undefined && FAR[S.opts.far][2]?.[0]; if (band && (r.drive < band[0] || r.drive > band[1])) notes.push(r.state1 && !S.opts.state ? 'The closer rides are on state trust land, which is off and needs a recreation permit. <button class="lnk" data-a="stateon">Allow it and look again</button><br>' : 'Not much fits at the distance you picked, so this one is outside it.');
  if (r.asked && r.minutes < r.asked * .8) notes.push(`Shorter than you asked. This is about as much as connects with these settings${r.vehicle === 'truck' ? '' : ' without riding on pavement'}.`);
  const sun = sunset(), now = Date.now(); if (now < sun && now + trip * 6e4 > sun) notes.push(`Start now and you’d finish after sunset, which is at ${clock(sun)}.`); else if (now > sun) notes.push('The sun is already down.');
  const hit = r.id && S.blocks.find(b => (b.v === 'bike' || b.v === r.vehicle) && onLine(r.P, b.p).d < 15); if (hit) notes.push(`You marked ${WHY[hit.why][1]} on this ride on ${day(hit.t)}.`);
  if (r.from === null) notes.push('No good road goes to this start, so you’d be off-road before the ride begins. Nothing else fit.');
  if (r.by) notes.push(r.by[1] < 60 ? `Goes right by ${esc(r.by[0])}.` : `Gets within ${feet(r.by[1])} of ${esc(r.by[0])}.`);
  if (r.vehicle === 'bike') notes.push(...gasNote(fuel(r.length, r.minutes, r.climb || 0) + (W ? fuel(W.there.L, W.there.minutes) + fuel(W.home.L, W.home.minutes) : 0), W ? 'door to door' : 'for the ride itself'));
  if (r.private > 30) notes.push(`${mi(r.private)} crosses private land.`);
  if (r.state > 30) notes.push(`${mi(r.state)} is on state trust land (permit needed).`);
  if (r.dim > 400) notes.push(`${mi(r.dim)} of it doesn’t show up in the aerial photos, so it may be faint or gone.`);
  if (r.paved > 150) notes.push(`${mi(r.paved)} is on pavement.`);
  if (r.repeat > .12) notes.push(`About ${Math.round(r.repeat * 100)}% is ground you cover twice.`);
  if (W && W.there.land.P > 30) notes.push(`The way there crosses ${mi(W.there.land.P)} of private land. There may be a gate.`);
  if (W && W.there.land.S > 30) notes.push(`The way there crosses ${mi(W.there.land.S)} of state trust land (permit needed).`);
  if (W && r.vehicle === 'bike' && r.less != null) notes.push(`Crossing state trust land would cut the pavement on the way to ${r.less < 160 ? 'almost nothing' : mi(r.less)}. ${r.state1 && r.drive !== undefined && notes.some(n => n.includes('stateon')) ? '' : 'It needs a recreation permit. <button class="lnk" data-a="stateway">Allow it and use that way</button><br>'}`);
  if (W && r.vehicle !== 'truck' && W.there.paved > 300) notes.push(r.vehicle === 'bike' ? `${mi(W.there.paved)} of the way there is paved, ${W.there.long > W.there.paved * .95 ? 'all in one stretch' : `${mi(W.there.long)} at the most in a row`}. A bike without a plate usually isn’t legal on streets, so you may want to trailer it.` : `${mi(W.there.paved)} of the way there is on streets, where a machine without a plate usually isn’t legal. You may want to trailer it.`);
  $('#rd').innerHTML = `<div class="act" style="margin-top:12px"><button class="btn pri" data-a="go">Start this ride</button><button class="btn${r.map === photos() ? ' on' : ''}" id="b-map" data-a="savemap">${mapBtn(r)}</button>${r.id ? '' : `<button class="btn" data-a="again">${picks.length > 1 ? 'Show me others' : 'Another one'}</button>`}<button class="btn${saved ? ' on' : ''}" data-a="keep">${saved ? 'Saved' : 'Save'}</button>${saved ? '<button class="btn" data-a="rateit">Rate this ride</button>' : ''}</div>
    ${W ? `<p class="way"><i></i><span>${S.opts.center ? 'From the middle of the map' : 'From here'} to the trail is <b>${mi(W.there.L)}, about ${dur(Math.max(5, W.there.minutes))}</b>. Door to door, the whole trip is about ${dur(trip)}.</span></p>` : ''}${notes.length ? `<div class="note">${notes.join(' ')}</div>` : ''}
    <div class="mix" style="margin-top:16px">${[1, 2, 3, 4].filter(d => r.byDiff[d] / tot > .005).map(d => `<i class="d${d}" style="flex:${r.byDiff[d]}"></i>`).join('')}</div>
    <div class="key">${[1, 2, 3, 4].filter(d => r.byDiff[d] / tot > .005).map(d => `<span><i class="d${d}"></i>${DIFF[d]} ${Math.max(1, Math.round(r.byDiff[d] / tot * 100))}%</span>`).join('')}${r.climb > 15 ? `<span>${(Math.round(r.climb * 3.281 / 50) * 50).toLocaleString()} ft of climbing</span>` : ''}</div>
    <div class="act">${W ? '' : '<button class="btn" data-a="way">Start from here</button>'}<a class="btn" target="_blank" rel="noopener" href="https://maps.apple.com/?daddr=${s[1]},${s[0]}&dirflg=d">Directions to start</a><button class="btn" data-a="gpx">Export GPX</button></div>
    <p class="soft" style="margin-top:14px">${known(r.vehicle) ? `Time is based on how fast you’ve really been riding, not counting stops. Fun and difficulty are estimates from map data.` : 'Fun, time and difficulty are estimates from map data. Times get closer to your real pace as you ride.'} Nobody has checked this route on the ground, so expect washouts and locked gates.</p>`;
  document.querySelectorAll('.dots button').forEach((b, i) => b.setAttribute('aria-pressed', picks[i] === r)); if ($('#nth')) $('#nth').textContent = `Ride ${picks.indexOf(r) + 1} of ${picks.length}. Swipe for more.`;
  drawRide(); if (!keepView) requestAnimationFrame(() => { if (ride === r && mode === 'result') fit(W ? r.P.concat(W.there.P) : r.P); });
}
// Sunset for Las Cruces on the given day, good to a couple of minutes.
function sunset(d = new Date()) {
  const R = Math.PI / 180, day = Math.round((Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()) - Date.UTC(2000, 0, 1)) / 864e5), n = day + .0008 + 106.78 / 360, M = (357.5291 + .98560028 * n) % 360, C = 1.9148 * Math.sin(M * R) + .02 * Math.sin(2 * M * R), l = (M + C + 282.9372) % 360, noon = n + .0053 * Math.sin(M * R) - .0069 * Math.sin(2 * l * R), dec = Math.asin(Math.sin(l * R) * Math.sin(23.44 * R)), h = Math.acos((Math.sin(-.833 * R) - Math.sin(32.32 * R) * Math.sin(dec)) / (Math.cos(32.32 * R) * Math.cos(dec))) / R;
  return Date.UTC(2000, 0, 1, 12) + (noon + h / 360) * 864e5;
}
const clock = t => new Date(t).toLocaleTimeString('en-US', { hour: 'numeric', minute: '2-digit' });
function keep() {
  if (ride.id && S.rides.some(x => x.id === ride.id)) return toast('Already saved.');
  ride.id = 'r' + Date.now().toString(36); const { path, score, way, less, fit, bad, wide, rank, drive, fresh, state1, title, asked, saving, ...r } = ride; ride.name = rideName(ride); ride.pm = r.pm = paceOf(r.vehicle); r.name = rideName(ride); r.P = r.P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]); S.rides.unshift(r); save(); showRide(true); toast('Ride saved.');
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
  document.body.classList.add('located'); puck.setLngLat(p); puck.getElement().classList.toggle('dir', gps.head !== null); puck.setRotation(gps.head || 0);
  const R = [], n = 40; for (let i = 0; i <= n; i++) R.push([p[0] + c.accuracy / 94100 * Math.cos(i / n * 6.2832), p[1] + c.accuracy / 110900 * Math.sin(i / n * 6.2832)]);
  setSrc('acc', c.accuracy > 15 ? [{ type: 'Feature', properties: {}, geometry: { type: 'Polygon', coordinates: [R] } }] : []);
  if (follow) map.easeTo({ center: p, bearing: (going || roam) && gps.head !== null ? gps.head : map.getBearing(), duration: 700, ...(going && Date.now() - going.t0 < 5000 ? { zoom: Math.max(map.getZoom(), 15) } : {}) });
  if (draw?.rec && c.accuracy < 60) {
    const l = draw.P[draw.P.length - 1], t = Date.now(); if (l && dist(l, p) > 150 && t - (draw.t || 0) > 15000) { if (draw.P.length > 1) draw.parts.push(draw.P); draw.P = [p]; draw.t = t; paintDraw(); toast('GPS cut out for a bit, so this carries on as a new piece.'); }   // never a straight line across what we didn't see
    else if (!l || dist(l, p) > 8) { draw.P.push(p); draw.t = t; paintDraw(); }
  }
  if ((going || roam) && (p[0] < BOX[0] || p[0] > BOX[2] || p[1] < BOX[1] || p[1] > BOX[3])) { const g = going || roam; if (!g.edge) { g.edge = 1; const t = 'You’ve left the mapped area. Nothing past here is on the map, so go back the way you came.'; say(t); toast(t); } }
  mark(p, c.accuracy); burn(p, c.accuracy); if (going) progress(c.speed > 0 ? c.speed : 0); else if (roam) roaming(); live();
}
async function gpsTap() {
  if (follow) { follow = false; gpsBtn(); return; }
  try { if (!gps) toast('Finding you…'); await locate(); follow = true; gpsBtn(); map.easeTo({ center: gps.p, zoom: Math.max(map.getZoom(), 14), duration: 800 }); $('#toast').hidden = true; if (gps.p[0] < BOX[0] || gps.p[0] > BOX[2] || gps.p[1] < BOX[1] || gps.p[1] > BOX[3]) toast('You are outside the mapped area.'); } catch (e) { toast(e.message); }
}
async function awake(on) { try { if (on && 'wakeLock' in navigator) wake = await navigator.wakeLock.request('screen'); else if (!on) { wake?.release(); wake = null; } } catch { } }
document.addEventListener('visibilitychange', () => {
  if (document.hidden) return live(true); if (!going && !roam && !draw?.rec) return; awake(true);
  if (watch !== null && gps && Date.now() - gps.t > 8000) { navigator.geolocation.clearWatch(watch); watch = null; locate().catch(() => { }); }   // GPS can stay dead after the phone was locked
});
addEventListener('pagehide', () => live(true));

/* ---------- picking up where you left off ---------- */
// A copy of the ride or recording in progress, in case the phone closes the app. Only the trail part of a ride is kept, never the way from home, and it is erased when you finish.
const LIVE = 'caliche.live', LIVE_P = 'caliche.live.path'; let liveAt = 0;
const drop = () => { try { localStorage.removeItem(LIVE); localStorage.removeItem(LIVE_P); } catch { } };
function liveKeep() {
  if (going.nav) { try { going.nav.back ? drop() : localStorage.setItem(LIVE_P, JSON.stringify({ nav: { p: going.nav.p, name: going.nav.name }, v: going.v })); } catch { } return; }   // only where you were going, never where you set off from
  const g = going, { path, score, way, less, fit, bad, wide, rank, drive, fresh, state1, asked, saving, ...r } = g.r || {};
  try { localStorage.setItem(LIVE_P, JSON.stringify({ P: g.P.slice(g.i0, g.i1 + 1), r: g.r ? r : null, min: g.legs[1], out: g.out || '' })); } catch { }
}
function live(now) {
  const t = Date.now(), d = draw && draw.P.length + draw.parts.length > 1; if (!going && !d) { if (now && liveAt && !waiting) { drop(); liveAt = 0; } return; } if (going?.nav?.back) return; if (!now && t - liveAt < 4000) return; liveAt = t;
  const g = going, q = P => P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]);
  try { localStorage.setItem(LIVE, JSON.stringify(g ? { t, ride: { at: Math.max(0, Math.min(g.cum[g.i1], g.at) - g.a), done: g.done, fresh, t0: g.t0 } } : { t, draw: { P: q(draw.P), parts: draw.parts.map(q), rec: draw.rec } })); } catch { }
}
function offerLive() {
  let d, w; try { d = JSON.parse(localStorage.getItem(LIVE)); w = JSON.parse(localStorage.getItem(LIVE_P)); } catch { } if (!d) return; const h = (Date.now() - d.t) / 36e5; liveAt = 1;
  if (d.draw) {
    draw = { P: d.draw.P, parts: d.draw.parts || [], rec: false, was: d.draw.rec }; const L = [...draw.parts, draw.P].reduce((s, P) => s + lineLen(P), 0);
    open(`<h2>${draw.was ? 'You were recording a trail' : 'You were drawing a trail'}</h2><p>${mi(L)} so far, saved ${h < 20 ? 'at ' + clock(d.t) : 'on ' + day(d.t)}.</p><div class="act"><button class="btn pri" data-a="resume">${draw.was ? 'Keep recording' : 'Keep drawing'}</button><button class="btn" data-a="enough">Save what I have</button><button class="btn bad" data-a="scrap">Throw it away</button></div>`, 'live'); paintDraw(); const A = [...draw.parts, draw.P].flat(); if (A.length) fit(A);
  } else if (d.ride && w?.nav && h < 18) {
    waiting = w; open(`<h2>You were heading to ${esc(w.nav.name)}</h2><p>The app closed at ${clock(d.t)}.</p><div class="act"><button class="btn pri" data-a="resume">Keep going</button><button class="btn" data-a="enough">I’m done</button></div>`, 'live');
  } else if (d.ride && w?.P?.length > 1 && h < 18) {
    waiting = { ...w, ...d.ride }; setSrc('ride', [line(w.P, { leg: w.out ? 1 : 0 })]);
    open(`<h2>${w.out ? 'You were heading out' : 'You were on a ride'}</h2><p>${w.r && !w.out ? esc(rideName({ ...w.r, P: w.r.P || w.P })) + '. ' : ''}The app closed at ${clock(d.t)}, ${mi(Math.max(0, lineLen(w.P) - d.ride.at))} from the end.</p><div class="act"><button class="btn pri" data-a="resume">Pick it back up</button><button class="btn" data-a="enough">End the ride</button></div>`, 'live'); fit(w.P);
  } else drop();
}
let waiting = null;
async function resume() {
  if (draw) { const was = draw.was; if (!was) { drawSheet(); drawTools(); return; } try { await locate(); } catch (e) { return toast(e.message); } Object.assign(draw, { rec: true, t: 0 }); drawTools(); follow = true; gpsBtn(); awake(true); drawSheet(); map.easeTo({ center: gps.p, zoom: 15.5 }); return; }
  const w = waiting; if (!w) return; if (w.nav) { if (!await findMe()) return; waiting = null; S.nav.v = w.v; dest = w.nav; drop(); liveAt = 0; mode = ''; return goTo(true); } waiting = null; ride = w.r; fresh = w.fresh || 0; begin({ P: w.P, r: w.r, turns: netForks(net, w.P), i0: 0, i1: w.P.length - 1, legs: [0, w.min, 0], done: w.done || 0, at: w.at || 0, t0: w.t0, out: w.out || undefined }, 'Picking up where you left off.');
}
function enough() {
  if (draw) return nameDraw(); const w = waiting; waiting = null; drop(); liveAt = 0; if (!w?.r) { clearRide(); $('#sheet').hidden = true; mode = ''; return; }
  ride = w.r; ride.P ||= w.P; fresh = w.fresh || 0; finish(w.done);
}

/* ---------- marking trails as you ride them ---------- */
let cells = null, cover = new Map(), lastAt = null, lastHit = null, from = null, moved = 0, misses = 0, pend = new Set(), fresh = 0, saveT = null, grade = 0;
const cell = p => Math.floor(p[0] * 94100 / 150) + ',' + Math.floor(p[1] * 110900 / 150);
function buildCells() {
  cells = new Map(); for (const e of net.edges) if (!e.gone) for (let k = 1; k < e.P.length; k++) { const a = e.P[k - 1], b = e.P[k], n = Math.ceil(dist(a, b) / 75); let was = ''; for (let j = 0; j <= n; j++) { const c = cell([a[0] + (b[0] - a[0]) * j / n, a[1] + (b[1] - a[1]) * j / n]); if (c === was) continue; was = c; cells.has(c) ? cells.get(c).push([e.i, k]) : cells.set(c, [[e.i, k]]); } }
}
// Counts a trail as ridden once you have moved along at least 60% of it. Needs a decent fix, and travel in line with the trail, so crossing one doesn't count.
// Nothing counts unless you've got 100 m away from where you were in the last minute and a half, so a drifting signal while parked can't mark one.
const unpend = () => { for (const i of pend) cover.delete(i); pend.clear(); };
function miss(jump) { lastHit = null; grade = 0; if (jump || ++misses > 2) { from = null; moved = 0; unpend(); } }
function mark(p, acc) {
  if (acc > 35) return; const a = lastAt, t = Date.now(); if (!a) { lastAt = { p, t }; return; }
  const d = dist(a.p, p); if (d < 7) return; lastAt = { p, t }; if (d > 200) { miss(true); return; } if (d / Math.max(.5, (t - a.t) / 1000) > 27 && t - a.t > 400) { miss(true); return; }
  if (!cells) buildCells(); const reach = Math.max(14, Math.min(acc, 25)), hx = (p[0] - a.p[0]) * 94100 / d, hy = (p[1] - a.p[1]) * 110900 / d, near = new Set(); let b = null;
  for (const dx of [-60, 0, 60]) for (const dy of [-60, 0, 60]) near.add(cell([p[0] + dx / 94100, p[1] + dy / 110900]));
  for (const c of near) for (const [i, k] of cells.get(c) || []) {
    const e = net.edges[i], u = e.P[k - 1], v = e.P[k], sx = (v[0] - u[0]) * 94100, sy = (v[1] - u[1]) * 110900, l = Math.hypot(sx, sy); if (!l) continue; if (Math.abs(sx * hx + sy * hy) / l < .8) continue;
    const f = Math.max(0, Math.min(1, ((p[0] - u[0]) * 94100 * sx + (p[1] - u[1]) * 110900 * sy) / l / l)), q = dist(p, [u[0] + f * (v[0] - u[0]), u[1] + f * (v[1] - u[1])]); if (q < reach && (!b || q < b.q)) b = { q, i, k, f, l, on: sx * hx + sy * hy > 0 };
  }
  if (!b) { miss(); return; } const e = net.edges[b.i]; if (e.k === 'R' || e.k === 'F' || e.c) { miss(); return; }
  grade = (b.on ? e.up : e.dn) / Math.max(1, e.L0); misses = 0; if (!from) from = { p, t }; else if (dist(from.p, p) >= 100) { from = { p, t }; moved = t; } else if (t - from.t > 9e4) { from = { p, t }; if (t - moved > 9e4) unpend(); }
  const sec = (t - a.t) / 1000, real = t - moved < 9e4; const v = going?.v || roam?.v; if (v && real && sec < 15) { learnPace(e, v, d, sec); clearTimeout(saveT); saveT = setTimeout(save, 4000); }   // a gap over 15 s means you stopped
  let at = b.f * b.l; for (let k = 1; k < b.k; k++) at += dist(e.P[k - 1], e.P[k]);
  const n = Math.max(1, Math.ceil(e.L / 40)), g = cover.get(b.i) || new Set(), x = Math.min(n - 1, Math.floor(at / 40)), y = lastHit?.i === b.i ? lastHit.x : x; for (let m = Math.min(x, y); m <= Math.max(x, y); m++) g.add(m); cover.set(b.i, g); lastHit = { i: b.i, x };
  if (g.size >= Math.ceil(n * .6) && !ridden(e)) pend.add(b.i);
  if (!real || !pend.size) return; for (const i of pend) { const f = net.edges[i]; S.ridden[f.key] = 1; fresh += f.L; } pend.clear(); paintRode(); clearTimeout(saveT); saveT = setTimeout(save, 1500);
}
const paced = v => Object.values(PACE[v] || {}).reduce((s, b) => s + b[2], 0), known = v => paced(v) > 3200;
function paceLine(v) { const x = Math.round((paceOf(v) - 1) * 20) * 5; return `${VEH[v]}: ${x ? `about ${Math.abs(x)}% ${x > 0 ? 'faster' : 'slower'} than my guess` : 'right about what I guessed'}, from ${mi(paced(v))} of riding.`; }

/* ---------- voice ---------- */
function say(t) { try { navigator.vibrate?.([180, 80, 180]); } catch { } if (S.mute || !('speechSynthesis' in window)) return; try { speechSynthesis.cancel(); const u = new SpeechSynthesisUtterance(t); u.rate = 1.02; u.lang = 'en-US'; speechSynthesis.speak(u); } catch { } }
const feet = m => m < 300 ? Math.max(50, Math.round(m * 3.281 / 50) * 50) + ' ft' : mi(m), spoken = m => feet(m).replace('ft', 'feet').replace('mi', 'miles').replace(/^1.0 miles/, '1 mile');
const call = t => /^(left|right)$/i.test(t) ? 'turn ' + t.toLowerCase() : t.toLowerCase(), SPIN = { Left: -90, Right: 90, 'Sharp left': -135, 'Sharp right': 135, 'Keep left': -35, 'Keep right': 35, 'Turn around': 180 };

/* ---------- following a ride ---------- */
const lengths = P => { const c = [0]; for (let i = 1; i < P.length; i++) c.push(c[i - 1] + dist(P[i - 1], P[i])); return c; };
function begin(g, hello) {
  roam = null; const v = g.v || g.r?.vehicle || S.opts.vehicle; going = { cum: lengths(g.P), at: 0, t0: Date.now(), mv: 0, pl: 0, ...g, v }; if (!going.tm) { const t = (a, b, m) => b > a ? timeline(net, g.P.slice(a, b + 1), v, m) : [0], z = g.P.length - 1, A = t(0, g.i0, g.legs[0]), B = t(g.i0, g.i1, g.legs[1]), C = t(g.i1, z, g.legs[2]), T = A.concat(B.slice(1).map(x => x + A[A.length - 1])); going.tm = T.concat(C.slice(1).map(x => x + T[T.length - 1])); } going.a = going.cum[going.i0]; going.b = going.out ? Infinity : going.cum[going.i1]; liveKeep(); going.turns = g.turns.map(x => ({ t: x.t, at: going.cum[x.i] })).filter(x => x.at > 5); if (!g.quiet) { $('#sheet').hidden = true; mode = ''; } gasAt = null; $('#bar').hidden = false; setSrc('spot', []); document.body.classList.add('riding'); $('#nav').hidden = false; $('#find').hidden = true; $('#hits').hidden = true; voiceBtn(); awake(true); if (hello) say(hello); progress(0); live(true); if (g.quiet) return;
  if (!follow) gpsTap(); else if (gps) map.easeTo({ center: gps.p, zoom: 15 });
}
function startRide() {
  const r = ride, W = r.way, A = W ? W.there.P : [], P = W ? [...A, ...r.P, ...W.home.P] : r.P, cum = lengths(P), off = A.length; fresh = 0;
  // junctions on the ride itself, with a step either side so the turn onto and off the trail counts too
  const pre = W && A.length > 1 ? [A[A.length - 2]] : [], post = W && W.home.P.length > 1 ? [W.home.P[1]] : [], turns = netForks(net, [...pre, ...r.P, ...post]).map(x => ({ i: x.i - pre.length + off, t: x.t }));
  if (W) turns.unshift(...W.there.forks); if (W) turns.push(...W.home.forks.map(x => ({ i: x.i + off + r.P.length, t: x.t })));
  begin({ P, r, turns, i0: off, i1: off + r.P.length - 1, homeP: W?.home.P, homeT: W?.home.forks, legs: [W ? W.there.minutes : 0, r.minutes, W ? W.home.minutes : 0], done: 0 }, 'Ride started. I’ll call out the turns.');
}
function stopRide() {
  if (roam) return endRoam(); const g = going, r = g.r; going = null; $('#bar').hidden = true; live(true); awake(false); try { speechSynthesis.cancel(); } catch { } document.body.classList.remove('riding'); $('#nav').hidden = true; $('#find').hidden = false; map.easeTo({ bearing: 0 }); if (saveT) save();
  if (g.nav) return there(g); if (!r) { clearRide(); return; } ride = r; finish(g.done);
}
// Rate a ride only if GPS saw you on a good part of it. Otherwise say plainly what was logged.
function finish(done) {
  if (done > Math.min(2400, ride.length * .25)) return rateSheet(done);
  showRide(); toast(fresh > 80 ? `Logged ${mi(fresh)} of trail.` : 'Nothing logged. Trails only count once GPS sees you riding them.');
}
function voiceBtn() { const b = $('#b-voice'); b.classList.toggle('mute', S.mute); b.setAttribute('aria-label', S.mute ? 'Turn voice on' : 'Turn voice off'); }

/* ---------- way out ---------- */
async function wayOut() {
  if (mode === 'draw') return toast('Finish or close your drawing first.'); if (!await findMe()) return; if (!await loadStreets()) return; const r = going?.r || null, o = { ...S.opts, vehicle: going?.v || roam?.v || S.opts.vehicle }, w = streets.exit(net, o, gps.p), back = r && !(dist(gps.p, r.P[0]) < 150) ? streets.exit(net, o, gps.p, r.P[0]) : null;
  if (w?.on) return toast('You’re already on a paved road.'); if (!w) return toast('No way to a paved road on the map from here. Go back the way you came.');
  out = { w, back }; const sun = sunset(), left = (sun - Date.now()) / 6e4, notes = [];
  if (w.off > 60) notes.push(`You’re about ${feet(w.off)} from the nearest trail. Head there first.`); if (w.land.P > 30) notes.push(`It crosses ${mi(w.land.P)} of private land, so there may be a gate.`); if (w.tight) notes.push('Part of it looks tight for your vehicle, but nothing else connects.');
  if (left > 0 && left < 180) notes.push(`Sunset is at ${clock(sun)}, in ${dur(Math.max(5, left))}.`);
  open(`<h2>Way out</h2><p>The fastest way to a paved road is <b>${mi(w.L)}, about ${dur(Math.max(5, w.minutes))}</b>.</p>${notes.length ? `<div class="note">${notes.join(' ')}</div>` : ''}
    <div class="act"><button class="btn pri" data-a="takeout" data-v="w">Take me to pavement</button>${back?.P ? `<button class="btn" data-a="takeout" data-v="back">Back to the ride’s start, ${mi(back.L)}</button>` : ''}</div>
    <p class="soft" style="margin-top:12px">Picked from map data, so a gate or washout could still block it. In an emergency call 911.</p>`, 'out');
}
function takeOut(k) {
  const w = out[k], g = going; setSrc('ride', [line(w.P, { leg: 1 })]);
  begin({ P: w.P, v: g?.v || roam?.v, r: g?.r || null, done: g?.done || 0, turns: w.forks, i0: 0, i1: w.P.length - 1, legs: [0, w.minutes, 0], out: k === 'w' ? 'to pavement' : 'to the ride’s start' }, `Heading out. ${spoken(w.L)} ${k === 'w' ? 'to pavement' : 'to the start'}.`);
}

/* ---------- rating a ride ---------- */
const WISH = { hard: ['Rougher', 1], soft: ['Smoother', -1], curve: ['More curves', 1], hill: ['More hills', 1], view: ['Better views', 1] };
function rateSheet(done) {
  rate ||= { up: null, wish: {}, done, fresh }; const all = ride.keys && net.edges.filter(e => ride.keys.includes(e.key)), left = rate.done > ride.length * .5 && all?.filter(e => !ridden(e) && e.k !== 'R') || [];
  open(`<h2>How was it?</h2><p class="soft">${esc(rideName(ride))}${rate.done ? `. You covered ${mi(rate.done)} of it` : ''}${rate.fresh > 80 ? `, and ${mi(rate.fresh)} was new ground` : ''}.</p>
    <div class="thumbs"><button data-a="thumb" data-v="1" aria-pressed="${rate.up === 1}"><svg viewBox="0 0 24 24"><path d="M7 11v9H3v-9zM7 11l4-8c1.700 2 2.500 2.500 2 6h6c1.500 0 2.200 1 2 2.300l-1.300 7c-.2 1-1 1.700-2 1.700H7"/></svg>Fun</button><button data-a="thumb" data-v="-1" aria-pressed="${rate.up === -1}"><svg viewBox="0 0 24 24"><path d="M7 13V4H3v9zM7 13l4 8c1.700-1 2.500-2.500 2-6h6c1.500 0 2.200-1 2-2.300l-1.300-7c-.2-1-1-1.700-2-1.700H7"/></svg>Not great</button></div>
    ${rate.up === null ? '' : `<h3>What do you want more of next time?</h3><div class="moods">${Object.entries(WISH).map(([k, v]) => `<button data-a="wish" data-v="${k}" aria-pressed="${!!rate.wish[k]}">${v[0]}</button>`).join('')}</div>`}
    <div class="act">${rate.up === null ? '' : '<button class="btn pri" data-a="rated">Save rating</button>'}${left.length ? `<button class="btn" data-a="rodeall">Mark the whole ride as ridden</button>` : ''}<button class="btn" data-a="norate">Skip</button></div>`, 'rate');
}
function saveRating() {
  const t = S.taste, r = ride, cl = (x, m = 1) => Math.max(-m, Math.min(m, x)), tot = r.byDiff.reduce((a, b) => a + b, 0) || 1, hard = (r.byDiff[2] * .35 + r.byDiff[3] * .8 + r.byDiff[4]) / tot;
  if (r.curve !== undefined) for (const k of ['curve', 'hill', 'view']) t[k] = cl(t[k] + rate.up * .2 * (r[k] - 4.5) / 4.5); t.hard = cl(t.hard + rate.up * .25 * (hard - .3));
  for (const k in rate.wish) if (rate.wish[k]) { const f = k === 'soft' ? 'hard' : k; t[f] = cl(t[f] + .35 * WISH[k][1]); }
  for (const k of r.keys || []) S.like[k] = +cl((S.like[k] || 0) + rate.up * .5).toFixed(2); t.n++; save(); rate = null; clearRide(); $('#sheet').hidden = true; mode = ''; toast(`Got it. ${learned() || 'The next picks will lean on that.'}`);
}
function learned() { const t = S.taste, L = []; if (!t.n) return ''; if (t.curve > .12) L.push('curves'); if (t.hill > .12) L.push('hills'); if (t.view > .12) L.push('views'); if (t.hard > .12) L.push('rougher trails'); if (t.hard < -.12) L.push('smoother trails'); return L.length ? 'You like ' + (L.length > 1 ? L.slice(0, -1).join(', ') + ' and ' : '') + L[L.length - 1] + '.' : ''; }

function closest(P, cum, p, lo, hi) {
  let b = { d: Infinity, at: 0 };
  for (let i = 1; i < P.length; i++) {
    if (cum[i] < lo || cum[i - 1] > hi) continue; const a = P[i - 1], c = P[i], dx = (c[0] - a[0]) * 94100, dy = (c[1] - a[1]) * 110900, l = dx * dx + dy * dy, f = l ? Math.max(0, Math.min(1, ((p[0] - a[0]) * 94100 * dx + (p[1] - a[1]) * 110900 * dy) / l)) : 0;
    const d = dist(p, [a[0] + f * (c[0] - a[0]), a[1] + f * (c[1] - a[1])]); if (d < b.d) b = { d, at: cum[i - 1] + f * (cum[i] - cum[i - 1]) };
  }
  return b;
}
function progress(speed) {
  const g = going, tot = g.cum[g.cum.length - 1], now = Date.now(); let big = mi(tot), txt = 'Waiting for GPS…', sub = '', off = false, spin = null, done = false;
  if (gps) {
    // stay on the stretch we were on, so a route that doubles back does not jump ahead
    let c = closest(g.P, g.cum, gps.p, g.at - 300, g.at + 900); if (c.d > 80) { const all = closest(g.P, g.cum, gps.p, 0, tot); if (all.d < c.d - 40) c = all; }
    if (c.d < 80) {
      const step = c.at - g.at, sec = (now - (g.tl || 0)) / 1000; if (g.on && step > 0 && step < 250 && sec < 15 && step > .7 * sec) { g.mv += sec / 60; g.pl += clockAt(g, c.at) - clockAt(g, g.at); } g.tl = now; g.gone = 0; if (g.rn && now - g.re > 40000) g.rn = 0;   // moving time against the time I guessed for the same stretch
      const s = g.out ? 1 : c.at < g.a ? 0 : c.at > g.b ? 2 : 1, end = [g.a, Math.min(g.b, tot), tot][s], home = tot - c.at < 60 && (c.at > tot / 2);
      if (s === 1 && !g.out && c.at > g.at && g.on) g.done = Math.min(g.r.length, g.done + Math.min(200, c.at - Math.max(g.at, g.a))); if (g.on && g.leg === 0 && s === 1) say('You’re at the trail.'); if (g.lost > 2) say('Back on the route.'); g.at = c.at; g.on = true; g.leg = s; g.lost = 0;
      const next = g.turns.find(x => x.at > c.at + 4), d = next ? next.at - c.at : Infinity, left = mi(end - c.at) + ' ' + (g.out || (s === 0 ? 'to the trail' : s === 2 ? 'to get back' : 'left'));
      if (home) { done = true; big = 'Done'; txt = g.nav ? 'You’re there.' : g.out ? 'You made it out.' : 'You made it back.'; if (!g.end) { g.end = 1; say(txt); } }
      else if (d < 800) {
        big = feet(d); spin = SPIN[next.t] ?? 0; const then = g.turns.find(x => x.at > next.at + 4 && x.at - next.at < 70); txt = next.t + (then ? ', then ' + then.t.toLowerCase() : ''); sub = g.nav ? '' : left;
        // called about 8 seconds ahead, and again at the fork if the first call was well before it
        const far = Math.max(75, speed * 8), close = Math.max(22, speed * 2.5); if (!next.said && d < far) { next.said = d; say((d < 40 ? '' : `In ${spoken(d)}, `) + call(next.t) + (then ? ', then ' + call(then.t) : '')); } else if (next.said > close + 35 && !next.now && d < close) { next.now = 1; say(call(next.t) + ' now'); }
      } else if (g.nav) { big = next ? mi(d) : 'Straight'; txt = next ? 'to the next turn' : 'to the end'; sub = next ? next.t : ''; }   // the bar below already has what's left
      else { big = left.split(' ').slice(0, 2).join(' '); txt = left.split(' ').slice(2).join(' '); sub = next ? 'Next turn in ' + mi(d) : ''; }
      const mins = timeLeft(g), sun = sunset(), late = now < sun && now + mins * 6e4 > sun - 9e5 && !home;
      if (late) { sub += (sub ? '. ' : '') + `Sunset ${clock(sun)}`; if (!g.dark) { g.dark = 1; g.darkAt = now; } if (!g.told && now - g.darkAt > 4000) { g.told = 1; say(`Heads up. Sunset is at ${clock(sun)}, and you have about ${dur(Math.max(5, mins))} to go. Tap way out if you want to head back.`); } }
    } else { off = !!g.on; g.lost = (g.lost || 0) + 1; big = feet(c.d); txt = g.on ? 'off the route' : 'to the route'; if (g.on && g.lost === 3 && !g.nav) say('You’re off the route.'); if (g.nav && !g.busy) { g.gone ||= now; if (now - g.gone > (g.on ? 6000 : 20000) && speed > 1.5 && now - (g.re || 0) > Math.min(12e4, 15000 * 2 ** (g.rn || 0))) reroute(g.rn > 1 ? '' : 'New way.'); } }
  }
  const N = $('#nav'); N.classList.toggle('off', off); N.classList.toggle('turn', spin !== null); $('#n-arrow').style.transform = `rotate(${spin || 0}deg)`; $('#n-big').textContent = big; $('#n-txt').textContent = txt; $('#n-sub').textContent = sub; bar(timeLeft(g), tot - g.at, done);
  if (g.v === 'bike' && S.gas.left !== null && !done) {   // enough to finish? Heading somewhere, it's enough to ride back that counts, since that runs out first
    const back = g.nav && !g.nav.back, far = g.at + (g.nav?.rode || 0), need = back ? fuel(far, miles(far) / 18 * 60) : fuel(tot - g.at, timeLeft(g)); if (!g.short && far > 800 && need * 1.15 > S.gas.left && (g.on || !back)) { g.short = 1; const t = back ? 'Heads up. You have about enough gas to get back to where you started. Go much farther and you may not.' : 'Heads up. You may not have the gas to finish this.'; say(t); toast(t); }
  }
}
// Minutes along the route at a given distance, by my guess before you set off.
function clockAt(g, at) { let a = 0, b = g.cum.length - 1; while (b - a > 1) { const m = (a + b) >> 1; g.cum[m] <= at ? a = m : b = m; } const l = g.cum[b] - g.cum[a]; return g.tm[a] + (g.tm[b] - g.tm[a]) * (l ? Math.max(0, Math.min(1, (at - g.cum[a]) / l)) : 0); }
// What's left by that guess, corrected by how fast this ride is really going. Stops don't count.
const timeLeft = g => Math.max(0, g.tm[g.tm.length - 1] - clockAt(g, g.at)) * Math.max(.35, Math.min(3, (g.mv + 3) / (g.pl + 3)));
const short = m => { m = Math.max(1, Math.round(m)); return m < 60 ? m + ' min' : `${Math.floor(m / 60)} h ${m % 60} min`; };
function bar(min, m, done) {
  $('#r-time').textContent = done ? 'Done' : short(min); $('#r-time2').textContent = roam ? 'riding' : 'left'; $('#r-dist').textContent = done ? '0 mi' : mi(m); $('#r-dist2').textContent = roam ? 'ridden' : 'to go';
  const b = $('#r-gas'), g = S.gas; b.hidden = (going?.v || roam?.v) !== 'bike'; b.classList.toggle('low', g.left !== null && g.left < TANK * .25); $('#r-gas b').textContent = g.left === null ? 'Set' : '~' + pct(g.left); b.setAttribute('aria-label', g.left === null ? 'Set your gas level' : `Gas, about ${pct(g.left)}`);
}

/* ---------- take me there ---------- */
let found = null;
async function goTo(now, back) {
  if (!dest) return; const b = $('[data-a=goto]'), was = b?.textContent, to = dest; if (b) { b.disabled = true; b.textContent = 'Finding the way…'; } const undo = () => { if (b) { b.disabled = false; b.textContent = was; } };
  if (!await findMe() || !await loadStreets()) return undo(); await new Promise(r => setTimeout(r, 30)); if (dest !== to) return;
  const v = S.nav.v, f = streets.nav(net, { ...S.opts, vehicle: v, priv: S.nav.priv }, gps.p, to.p);
  if (f.fail) { undo(); toast(f.fail === 'start' ? 'You’re not near a road or trail I know, so I can’t start a route here.' : f.fail === 'end' ? 'Nothing you can ride goes near there.' : S.nav.priv ? 'Nothing on the map connects you to there.' : 'Nothing connects without crossing private land.'); if (mode === 'nav' && f.fail === 'none' && !S.nav.priv) { S.nav.priv = true; save(); goTo(); } return; }
  found = Object.assign(f, { to, v }); f.same = Math.abs(f.dirt.minutes - f.quick.minutes) < 2 && Math.abs(f.dirt.paved - f.quick.paved) < 500; if (now) { startNav(back); return; } navSheet();
}
const dirtShare = w => Math.round(100 * (1 - w.paved / Math.max(1, w.L)));
function navSheet(keep) {
  const f = found, w = f[S.nav.way], t = dirtShare(w), there = fuel(w.L, w.minutes, w.climb), notes = [], sun = sunset(), now = Date.now();
  if (w.off > 60) notes.push(`This gets you within ${feet(w.off)} of it. No trail or road on the map goes closer.`);
  if (S.nav.way === 'dirt' && w.L - f.quick.L > 8000 && w.L > f.quick.L * 1.3) notes.push(`This goes the long way around: ${mi(w.L - f.quick.L)} farther, to skip ${mi(f.quick.paved - w.paved)} of pavement.`);
  if (S.nav.way === 'dirt' && t < 80) notes.push(`It’s ${t}% dirt. That’s as much as I can find without going far out of the way.`);
  if (f.v === 'bike') { const n = gasNote(there * 2, 'there and back'); if (S.gas.left !== null && n.length && n[0].startsWith('<b>') && there * 1.15 < S.gas.left) n[0] = `<b>You have the gas to get there, but not to get back.</b> It takes about ${pct(there * 2)} of a tank there and back, and you have about ${pct(S.gas.left)}.`; notes.push(...n); }
  if (w.own > 30) notes.unshift(`Uses your own trail${w.mine[0] === 'My trail' ? '' : `, ${esc(list(w.mine))},`} for ${feet(w.own)}.`);
  if (w.own < 30 && f.loose === undefined) { const t = S.mine.find(t => (t.kind === 'T' || (t.kind === 'N' && f.v === 'bike')) && t.P.some(p => onLine(w.P, p).d < 1500) && gapsOf(t).some(g => g.q)); f.loose = t ? t.id : ''; } if (w.own < 30 && f.loose && S.mine.some(t => t.id === f.loose)) notes.unshift(`Your trail, ${esc(S.mine.find(t => t.id === f.loose).name)}, isn’t connected to the map, so this route can’t use it. <button class="lnk" data-a="joinup" data-id="${f.loose}">Connect it</button>`);
  if (f.v === 'bike' && w.busy > 80) notes.push(`${feet(w.busy)} is on a busy road. I couldn’t find a way around it.`);
  if (w.land.P > 30) notes.push(`${mi(w.land.P)} crosses private land, away from houses, farms and businesses as far as the map shows. Turn around if it’s gated or posted. <button class="lnk" data-a="navpriv">Stay off private land</button>`); else if (!S.nav.priv) notes.push('Staying off private land. <button class="lnk" data-a="navpriv">Allow it</button>');
  if (w.land.S > 30) notes.push(`${mi(w.land.S)} is on state trust land (permit needed).`);
  if (f.v !== 'truck' && w.paved > 300) notes.push(`${mi(w.paved)} is paved, ${mi(w.long)} at the most in a row, and it isn’t street legal there without a plate.`);
  if (now < sun && now + w.minutes * 6e4 > sun) notes.push(`You’d get there after sunset, which is at ${clock(sun)}.`); else if (now > sun) notes.push('The sun is already down.');
  const row = (k, n) => { const x = f[k]; return `<button data-a="navway" data-v="${k}" aria-pressed="${S.nav.way === k}"><b>${n}</b><span>${short(x.minutes)}</span><span>${mi(x.L)}</span><span>${dirtShare(x)}% dirt</span></button>`; };
  open(`<h2>To ${esc(f.to.name)}</h2><div class="seg" style="margin:12px 0 10px">${Object.entries(VEH).map(([k, n]) => `<button data-a="navv" data-v="${k}" aria-pressed="${f.v === k}">${n}</button>`).join('')}</div>
    <div class="ways">${f.same ? row('dirt', 'Best way').replace('aria-pressed="false"', 'aria-pressed="true"') : row('dirt', 'Most dirt') + row('quick', 'Quicker')}</div>
    <div class="act" style="margin-top:12px"><button class="btn pri" data-a="navgo">Start</button><button class="btn" id="b-nmap" data-a="navmap">${w.map === photos() ? 'Map saved' : 'Save the map'}</button></div>
    <p class="way"><i style="border-color:#e8480c"></i><span>Dirt</span><i></i><span>Pavement</span></p>${notes.length ? `<div class="note">${notes.map(n => `<p>${n}</p>`).join('')}</div>` : ''}
    <p class="soft" style="margin-top:14px">Nobody has checked this route on the ground, so expect washouts and locked gates.</p>`, 'nav');
  drawNav(w, f.to.p); if (!keep) requestAnimationFrame(() => { if (mode === 'nav') fit(w.P); });
}
const drawNav = (w, p) => { setSrc('ride', [...w.bits.map(b => line(b.P, { leg: b.paved ? 1 : 0 })), point(w.end)]); };
function startNav(back, carry) {
  const f = found, w = f.same ? f.dirt : f[S.nav.way]; if (!carry) fresh = 0; drawNav(w, f.to.p);
  begin({ P: w.P, r: null, v: f.v, tm: w.tm, turns: w.forks, i0: 0, i1: w.P.length - 1, legs: [0, w.minutes, 0], out: 'to go', nav: { p: f.to.p, name: f.to.name, start: gps.p, back, pace: paceOf(f.v), rode: 0 }, ...carry }, carry ? '' : `Heading to ${f.to.name}. ${spoken(w.L)}.`);
}
// Off the route or blocked: find the way again from here and carry on.
async function reroute(hi, no) {
  const g = going; if (!g?.nav || g.busy) return; g.busy = 1; g.re = Date.now(); await new Promise(r => setTimeout(r, 20)); if (going !== g) return;
  const f = await loadStreets() ? streets.nav(net, { ...S.opts, vehicle: g.v, priv: S.nav.priv }, gps.p, g.nav.p) : { fail: 1 }; if (going !== g) return; if (f.fail) { g.busy = 0; if (no) { say(no); toast(no); } return; }
  f.same = false; found = { ...f, to: { p: g.nav.p, name: g.nav.name }, v: g.v }; const w = f[S.nav.way], q = paceOf(g.v), t = `${hi} ${spoken(w.L)} to go.`; if (hi) { say(t); toast(t); }   // riding cross-country: look again less and less often, and stop announcing it
  startNav(g.nav.back, { nav: { ...g.nav, pace: q, rode: g.nav.rode + g.at }, t0: g.t0, mv: g.mv, pl: g.pl * g.nav.pace / q, re: g.re, rn: (g.rn || 0) + 1, short: g.short, quiet: 1 });
}
function there(g) {
  clearRide(); const n = g.nav, end = g.cum[g.cum.length - 1] - g.at < 90, d = n.rode + g.at; dest = { p: n.start, name: 'where you started', back: 1 };
  if (d < 150) return toast('Stopped.');
  open(`<h2>${end ? n.back ? 'You’re back' : 'You’re there' : 'Stopped'}</h2><p>${mi(d)} in ${short((Date.now() - g.t0) / 6e4)}, counting stops.${fresh > 80 ? ` Logged ${mi(fresh)} of new trail.` : ''}${g.v === 'bike' && S.gas.left !== null ? ` Gas is around ${pct(S.gas.left)}.` : ''}</p><div class="act">${n.back ? '' : '<button class="btn pri" data-a="goto">Take me back to the start</button>'}<button class="btn" data-a="shut">Done</button></div>`, 'there');
}

/* ---------- gas ---------- */
// A guess, since nothing can read the tank: distance, engine time, speed and climbing, on a stock KTM 450 SX-F. k corrects it from real fill-ups.
const TANK = 1.9, MPG = 25; let gasAt = null;
const fuel = (m, min, climb = 0) => { const d = miles(m), v = min > 0 ? d / min * 60 : 18; return S.gas.k / MPG * (.7 * d * (v > 35 ? 1 + (v - 35) * .012 : 1) + .1 * min + climb * .0025); };
const mpg = () => 1 / fuel(1609.344, 60 / 20), pct = g => Math.max(0, Math.round(g / TANK * 20) * 5) + '%';
function burn(p, acc) {
  if ((going?.v || roam?.v) !== 'bike') { gasAt = null; return; } if (acc > 40) return; const t = Date.now(), a = gasAt; if (!a) { gasAt = { p, t }; return; }
  const d = dist(a.p, p); if (d < Math.max(20, acc)) return; gasAt = { p, t }; const min = (t - a.t) / 6e4, gap = min > .5 && d > 200; if (d / Math.max(.02, min) > 2700) return;   // over 100 mph is a GPS jump
  const m = gap ? d * 1.25 : d, g = fuel(m, Math.min(min, m / 70), Math.max(0, grade * d)), G = S.gas; if (roam) roam.d += m; G.mi += m; if (G.since !== null) G.since += g;   // a gap means the phone was asleep: trails wind, so the real distance was longer
  if (G.left !== null) { G.left = Math.max(0, G.left - g); const f = G.left / TANK, lv = f < .1 ? 2 : f < .25 ? 1 : 0; if (lv > G.low) { G.low = lv; const x = lv > 1 ? 'Gas is very low, around 10 percent. Head for gas now.' : `Gas is around 25 percent, maybe ${Math.round(G.left * mpg())} miles.`; say(x); toast(x); } }
  clearTimeout(saveT); saveT = setTimeout(save, 4000); gasBtn();
}
// What a trip takes, against what's in the tank. Starts with <b> when it won't make it.
function gasNote(need, what) {
  const h = S.gas.left; if (need * 1.15 > TANK) return [`<b>This may take more than a full tank.</b> It needs about ${need.toFixed(1)} gallons ${what}, and yours holds ${TANK}. Bring extra gas or pick something shorter.`];
  if (h !== null && need * 1.15 > h) return [`<b>Fill up first.</b> It takes about ${pct(need)} of a tank ${what}, and you have about ${pct(h)}.`];
  return [`Uses about ${pct(Math.max(need, TANK * .05))} of a tank ${what}.${h === null ? ' <button class="lnk" data-a="gas">Set your gas</button>' : ''}`];
}
function gasBtn() { const b = $('#b-gas'); b.hidden = S.opts.vehicle !== 'bike' && S.gas.left === null; b.innerHTML = S.gas.left === null ? 'Gas' : 'Gas<br>' + pct(S.gas.left); b.classList.toggle('low', S.gas.left !== null && S.gas.left < TANK * .25); }
let ask = false;
function gasSheet() {
  const G = S.gas, l = G.left, riding = going || roam, f = l === null ? 0 : Math.round(l / TANK * 20) * 5;
  if (ask) { open(`<h2>How much went in?</h2><p class="soft">In gallons, off the pump or your gas can, if you filled it to the top. It teaches the meter how much your bike really drinks.</p><input class="txt" id="gal" type="text" inputmode="decimal" placeholder="Like 1.2" autocomplete="off" aria-label="Gallons added"><div class="act"><button class="btn pri" data-a="gassave">Save</button><button class="btn" data-a="gasskip">Not sure</button></div>`, 'gas'); return; }
  open(`<h2>Gas</h2>${l === null ? '<p>I don’t know how much you have yet. Fill up and tap Filled up, or set it by hand.</p>' : `<div class="nums"><div><b>~${pct(l)}</b>${l.toFixed(1)} of ${TANK} gal</div><div><b>~${Math.round(l * mpg())} mi</b>of trail left</div></div>`}<div class="tank${l !== null && l < TANK * .25 ? ' low' : ''}"><i style="width:${l === null ? 0 : l / TANK * 100}%"></i></div>
    <div class="act"><button class="btn pri" data-a="filled">Filled up</button>${riding ? '' : '<button class="btn" data-a="roam">Just ride, no route</button>'}</div>
    <h3>Set it by hand</h3><div class="dur"><output id="gv">${l === null ? '—' : f + '%'}</output><input type="range" id="gr" min="0" max="100" step="5" value="${f}" aria-label="Gas in the tank"></div>
    <p class="soft" style="margin-top:14px">This is an estimate, not a reading. It’s for a stock KTM 450 SX-F, about ${Math.round(mpg())} miles a gallon ${G.n ? `going by ${G.n === 1 ? 'your last fill-up' : `your last ${G.n} fill-ups`}` : 'until your fill-ups teach it better'}. It only counts miles while a route or Just ride is running, so look in the tank before a long one.</p>`, 'gas');
}
function filled(gal) {
  const G = S.gas; if (gal && G.since > .3) { G.k = Math.max(.5, Math.min(2.2, G.k * Math.max(.5, Math.min(2, gal / G.since)) ** (gal < G.since ? .4 : .7))); G.n++; }
  Object.assign(G, { left: TANK, since: 0, mi: 0, low: 0 }); ask = false; save(); gasBtn(); if (going) progress(0); else if (roam) roaming(); gasSheet(); toast(gal ? `Full. I’ll go with about ${Math.round(mpg())} miles a gallon.` : 'Full tank.');
}
// Riding with no route: just counts miles, gas and trails.
async function startRoam() {
  try { await locate(); } catch (e) { return toast(e.message); } clearRide(); roam = { v: 'bike', t0: Date.now(), d: 0 }; fresh = 0; gasAt = null; $('#sheet').hidden = true; mode = ''; document.body.classList.add('riding'); for (const x of ['#nav', '#bar']) $(x).hidden = false; $('#find').hidden = true; $('#hits').hidden = true; voiceBtn(); awake(true); roaming(); follow = false; gpsTap();
}
function roaming() { const N = $('#nav'); N.classList.remove('off', 'turn'); $('#n-big').textContent = 'Riding'; $('#n-txt').textContent = 'No route'; $('#n-sub').textContent = ''; bar((Date.now() - roam.t0) / 6e4, roam.d); }
function endRoam() { const r = roam; roam = null; awake(false); document.body.classList.remove('riding'); for (const x of ['#nav', '#bar']) $(x).hidden = true; $('#find').hidden = false; map.easeTo({ bearing: 0 }); save(); gasBtn(); toast(`${mi(r.d)} ridden.${fresh > 80 ? ` Logged ${mi(fresh)} of new trail.` : ''}`); }

/* ---------- drawing ---------- */
function startDraw() {
  if (ride) clearRide(); draw = { P: [], parts: [], rec: false }; if (S.base === 'topo') setBase('sat'); drawSheet(); drawTools();
}
function drawTools() {
  map.getCanvas().style.cursor = 'crosshair'; map.doubleClickZoom.disable();
}
function drawSheet() {
  open(`<h2>${draw.rec ? 'Recording' : 'Draw a trail'}</h2><p class="soft">${draw.rec ? 'Keep this screen open while you ride. An iPhone stops GPS for web apps when the screen locks.' : 'Tap along the track you see on the satellite view. Start or end on an existing trail to connect it.'}</p>
    <div class="nums"><div><b id="dl">0.0 mi</b>so far</div></div>
    <div class="act" style="margin-top:0">${draw.rec ? '' : '<button class="btn" data-a="undo">Undo</button><button class="btn" data-a="rec">Record with GPS</button>'}<button class="btn pri" data-a="drawn">${draw.rec ? 'Stop and save' : 'Save trail'}</button></div>`, 'draw'); paintDraw();
}
function paintDraw() { const P = draw.P, L = [...draw.parts, P]; live(); setSrc('draw', [...L.filter(P => P.length > 1).map(P => line(P)), ...(draw.rec ? P.slice(0, 1) : P).map(p => point(p))]); const l = $('#dl'); if (l) l.textContent = mi(L.reduce((s, P) => s + lineLen(P), 0)); }
function stopDraw() { if (draw?.rec) awake(false); draw = null; live(true); setSrc('draw', []); map.getCanvas().style.cursor = ''; map.doubleClickZoom.enable(); }
function nameDraw() {
  if (draw.P.length < 2 && !draw.parts.length) return toast(draw.rec ? 'Not enough GPS points yet.' : 'Tap at least two spots first.');
  if (draw.rec) { draw.rec = false; draw.gps = 1; awake(false); } draw.kind ||= 'T'; draw.d ||= 2;
  const seg = (a, v, L) => `<div class="seg">${L.map(([k, t]) => `<button data-a="dset" data-o="${a}" data-v="${k}" aria-pressed="${String(v) === String(k)}">${t}</button>`).join('')}</div>`;
  open(`<h2>Save this trail</h2><h3>Name</h3><input class="txt" id="dn" placeholder="Leave blank for “My trail”" value="${esc(draw.name || '')}" autocomplete="off">
    <h3>What fits on it?</h3>${seg('kind', draw.kind, [['T', 'Bronco'], ['N', 'Dirt bike'], ['F', 'Foot only']])}<h3>How hard is it?</h3>${seg('d', draw.d, [1, 2, 3, 4].map(d => [d, DIFF[d]]))}
    <div class="act"><button class="btn pri" data-a="dsave">Save trail</button></div>`, 'draw');
}
async function saveDraw() {
  const L = [...draw.parts, draw.P].map(P => P.map(p => [+p[0].toFixed(5), +p[1].toFixed(5)]).filter((p, i, a) => !i || p[0] !== a[i - 1][0] || p[1] !== a[i - 1][1])).filter(P => P.length > 1);
  if (!L.length) return toast('Those points are all in the same spot.');
  const name = $('#dn').value.trim() || 'My trail', T = L.map((P, i) => ({ id: 'm' + (Date.now() + i).toString(36), name: L.length > 1 ? `${name}, part ${i + 1}` : name, kind: draw.kind, d: +draw.d, P })), t = T[0], gps = draw.gps; S.mine.unshift(...T); delete S.hide.Y; save(); stopDraw(); rebuild(); mode = ''; toast('Trail saved.');
  // a traced line that stops just short of a road or trail was meant to reach it. A GPS track really did end there, so that one only gets the button
  if (!gps && t.kind !== 'F' && await loadStreets() && S.mine.includes(t)) { const G = gapsOf(t).filter(g => g.q && g.d < 150); if (G.length) { joinUp(t, G); joined = G.length > 1 ? 'both ends' : 'one end'; } } if (mode) return; showTrail(net.edges.find(e => e.id === t.id).i);
}

/* ---------- saved, layers ---------- */
function savedSheet() {
  if (!going) clearRide(); const it = (x, t, s, k) => `<div class="item"><button data-a="${k}" data-id="${x.id}">${esc(t)}<small>${s}</small></button><button class="del" data-a="del" data-id="${x.id}" aria-label="Delete ${esc(t)}"><svg viewBox="0 0 24 24"><path d="M5 7h14M10 7V4h4v3M7 7l1 13h8l1-13"/></svg></button></div>`;
  const rode = net.edges.reduce((s, e) => s + (ridden(e) && !e.gone ? e.L : 0), 0), L = learned(), all = net.edges.reduce((s, e) => s + (!e.c && e.k !== 'F' && e.k !== 'R' ? e.L : 0), 0);
  open(`<h2>Saved</h2><p class="soft">${rode ? `You’ve ridden ${mi(rode)} out of ${mi(all)} of dirt. Those trails glow green on the map. <button class="lnk" data-a="unride">Clear them</button>` : `Nothing ridden yet. Trails only count once GPS sees you riding them. There’s ${mi(all)} of dirt to go.`}</p>${S.taste.n ? `<p class="soft">From ${S.taste.n} rating${S.taste.n > 1 ? 's' : ''}: ${L ? L[0].toLowerCase() + L.slice(1) : 'no clear pattern yet.'} <button class="lnk" data-a="forget">Start over</button></p>` : ''}
    ${Object.keys(VEH).some(known) ? `<h3>Your pace</h3><p class="soft">${Object.keys(VEH).filter(known).map(paceLine).join('<br>')} <button class="lnk" data-a="forgetpace">Start over</button></p>` : ''}<h3>Rides</h3>${S.rides.length ? S.rides.map(r => it(r, r.name, `${mi(r.length)}, ${dur(r.minutes)}, ${VEH[r.vehicle]}`, 'openride')).join('') : '<p class="soft">No saved rides yet. Pick one and tap Save.</p>'}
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
    <h3>Places shown</h3>${Object.entries({ pk: 'Tap one for its height.', cv: 'Only well-known ones with public records.', mn: 'Mines, prospects, tunnels and shafts. More show up as you zoom in.' }).map(([k, s]) => `<label class="row"><span class="pic" data-p="${k}"></span><span>${PLACES[k][0]}<small>${s}</small></span><input type="checkbox" data-l="${k}" ${S.hide[k] ? '' : 'checked'}></label>`).join('')}<p class="soft">Faded ones are on closed land, such as the missile range.</p>
    <h3>No signal out there?</h3><p class="soft">Trails always work offline. The photos don’t, unless you save them first. Tap Save the map on a ride to get its whole route, or save the area on screen here.</p><div class="act" style="margin-top:8px"><button class="btn" data-a="offline">Save this view offline</button></div>
    <h3>About the data</h3><p class="soft">Zoomed out, you only see the longer, more interesting trails. Zoom in for the rest. Trails come from OpenStreetMap, BLM, USGS and the US Census. Vehicle type and difficulty are mostly guesses from the map tags and the slope. The fun score ranks each trail’s curves, hills and mountain views against the rest of the dirt here, then takes points off for pavement, plain graded road and backtracking. Width is measured from aerial photos on about two thirds of the trails, and can be wrong by a few feet. If a trail says nothing about width, the photos weren’t clear enough to tell. Dashed trails were traced from those photos and nobody has checked them on the ground. Land boundaries are BLM’s and can be off by a few hundred feet. BLM land inside the monument may allow only marked routes, so signs beat this map. Mines come from USGS records and old USGS topo maps.</p>`, 'layers');
  for (const el of document.querySelectorAll('.pic')) { const c = document.createElement('canvas'); c.width = c.height = 80; c.getContext('2d').putImageData(badge(el.dataset.p), 0, 0); el.append(c); }
}
const tileUrl = (src, z, x, y) => `${G}${src}/MapServer/tile/${z}/${y}/${x}`, tx = (l, z) => Math.floor((l + 180) / 360 * 2 ** z), ty = (l, z) => Math.floor((1 - Math.asinh(Math.tan(l * Math.PI / 180)) / Math.PI) / 2 * 2 ** z), photos = () => S.base === 'topo' ? 'USGSTopo' : 'USGSImageryOnly';
// Fetches map pictures into the phone's saved copy, six at a time. Returns how many failed.
async function saveTiles(T, tell) {
  navigator.storage?.persist?.(); const c = await caches.open('caliche-tiles'), all = T.length; let bad = 0, done = 0;
  const work = async () => { while (T.length) { const u = T.pop(); try { if (!await c.match(u)) { const r = await fetch(u); if (r.ok) await c.put(u, r); else if (r.status !== 404) bad++; } } catch { bad++; } if (++done % 10 === 0) tell(done / all); } };
  await Promise.all(Array.from({ length: 6 }, work)); return bad;
}
async function offline() {
  const b = map.getBounds(), T = [], src = photos(); for (let z = 9; z <= 16; z++) for (let x = tx(b.getWest(), z); x <= tx(b.getEast(), z); x++) for (let y = ty(b.getNorth(), z); y <= ty(b.getSouth(), z); y++) T.push(tileUrl(src, z, x, y));
  if (T.length > 2500) return toast('That’s too big an area. Zoom in to about 10 miles across and try again.');
  if (!('caches' in window)) return toast('This browser can’t save maps offline.');
  const btn = $('[data-a=offline]'); btn.disabled = true; const bad = await saveTiles(T, f => btn.textContent = `Saving, ${Math.round(f * 100)}%`); btn.disabled = false; btn.textContent = 'Save this view offline'; toast(bad ? `Saved, but ${bad} pictures failed. Try again to fill the gaps.` : 'Saved. This area works with no signal.');
}
// Every picture within about a quarter mile of the ride and the way there.
function rideTiles(r) {
  const T = new Set(), src = photos(), add = (P, top) => { for (let k = 1; k < P.length; k++) { const a = P[k - 1], b = P[k], n = Math.ceil(dist(a, b) / 200); for (let j = 0; j <= n; j++) { const x = a[0] + (b[0] - a[0]) * j / n, y = a[1] + (b[1] - a[1]) * j / n; for (let z = 9; z <= top; z++) for (const dx of [-.0045, 0, .0045]) for (const dy of [-.0038, 0, .0038]) T.add(tileUrl(src, z, tx(x + dx, z), ty(y + dy, z))); } } };
  add(r.P, 16); if (r.way) { add(r.way.there.P, 14); add(r.way.home.P, 14); } return [...T];
}
const mapBtn = r => r.saving !== undefined ? `Saving map, ${Math.round(r.saving * 100)}%` : r.map === photos() ? 'Map saved' : 'Save the map';
async function savemap() {
  const r = ride, src = photos(); if (r.saving !== undefined) return; if (r.map === src) return toast('The map for this ride is already on your phone.'); if (!('caches' in window)) return toast('This browser can’t save maps offline.'); if (!navigator.onLine) return toast('No signal right now. Save the map before you leave.');
  const show = () => { const b = $('#b-map'); if (b && ride === r) { b.textContent = mapBtn(r); b.classList.toggle('on', r.map === src); } }; r.saving = 0; show(); let bad; try { bad = await saveTiles(rideTiles(r), f => { r.saving = f; show(); }); } catch { bad = 1; }
  delete r.saving; if (!bad) { r.map = src; const k = S.rides.find(x => x.id && x.id === r.id); if (k) { k.map = src; save(); } } show(); toast(bad ? 'Some pictures didn’t come through. Tap it again to fill the gaps.' : 'Map saved. This whole ride works with no signal.');
}
async function restore(f) {
  try {
    const d = JSON.parse(await f.text()); if (d.app !== 'caliche') throw 0; const add = (a, b) => { const h = new Set(a.map(x => x.id)); return a.concat((b || []).filter(x => x && x.id && Array.isArray(x.P) && x.P.length > 1 && !h.has(x.id))); };
    S.mine = add(S.mine, d.mine); S.rides = add(S.rides, d.rides); for (const x of S.rides) if (!VEH[x.vehicle]) x.vehicle = 'truck'; S.over = { ...d.over, ...S.over }; if (d.rv === 1) S.ridden = { ...d.ridden, ...S.ridden }; S.like = { ...d.like, ...S.like }; if (!S.taste.n && d.taste) S.taste = { ...S.taste, ...d.taste }; if (d.pace && !Object.keys(S.pace).length) S.pace = setPace(d.pace); const has = new Set(S.blocks.map(b => b.id)); S.blocks = S.blocks.concat((d.blocks || []).filter(b => b && b.id && WHY[b.why] && Array.isArray(b.p) && !has.has(b.id))); if (d.gas && S.gas.left === null && !S.gas.n) S.gas = { ...S.gas, ...d.gas }; save(); rebuild(); gasBtn(); savedSheet(); toast('Backup loaded and added to what’s here.');
  } catch { toast('That file isn’t a Caliche backup.'); }
}

/* ---------- taps ---------- */
const redo = f => { const t = $('#sheet').scrollTop; f(); $('#sheet').scrollTop = t; };
const ACT = {
  opt(b) { const o = b.dataset.o, v = b.dataset.v; S.opts[o] = o === 'diff' ? +v : v; save(); gasBtn(); redo(rideSheet); },
  mood(b) { const k = b.dataset.v; Object.assign(S.opts, { mood: k, minutes: MOODS[k].minutes, diff: MOODS[k].diff }); save(); redo(rideSheet); },
  goto() { goTo(!!dest?.back, dest?.back); }, navgo() { startNav(); }, navway(b) { S.nav.way = b.dataset.v; save(); redo(navSheet); }, navv(b) { S.nav.v = b.dataset.v; save(); goTo(); }, navpriv() { S.nav.priv = !S.nav.priv; save(); goTo(); }, shut() { close(); },
  async navmap(b) { const w = found.same ? found.dirt : found[S.nav.way], src = photos(); if (b.disabled) return; if (w.map === src) return toast('The map for this route is already on your phone.'); if (!('caches' in window)) return toast('This browser can’t save maps offline.'); if (!navigator.onLine) return toast('No signal right now. Save the map before you leave.'); b.disabled = true; let bad; try { bad = await saveTiles(rideTiles({ P: w.P }), f => b.textContent = `Saving map, ${Math.round(f * 100)}%`); } catch { bad = 1; } b.disabled = false; if (!bad) w.map = src; b.textContent = bad ? 'Save the map' : 'Map saved'; toast(bad ? 'Some pictures didn’t come through. Tap it again to fill the gaps.' : 'Map saved. This route works with no signal.'); },
  gas() { ask = false; gasSheet(); }, filled() { if (S.gas.since > .3) { ask = true; gasSheet(); } else filled(); }, gassave() { const g = parseFloat($('#gal').value.replace(',', '.')); if (!(g > .05 && g <= TANK + .2)) return toast(`Type the gallons, up to ${TANK}.`); filled(g); }, gasskip() { filled(); }, roam: startRoam,
  roll() { roll(); }, again() { roll(lastFrom, true, lastPlace); }, go: startRide, keep, stop: stopRide, takeout(b) { takeOut(b.dataset.v); },
  dot(b) { const C = $('.cards'); C.scrollTo({ left: C.children[b.dataset.v].offsetLeft - C.children[0].offsetLeft, behavior: 'smooth' }); },
  rateit() { rate = null; fresh = 0; rateSheet(0); }, thumb(b) { rate.up = +b.dataset.v; redo(rateSheet); }, wish(b) { const k = b.dataset.v; rate.wish[k] = !rate.wish[k]; if (rate.wish[k] && k === 'hard') rate.wish.soft = false; if (rate.wish[k] && k === 'soft') rate.wish.hard = false; redo(rateSheet); }, rated: saveRating, norate() { rate = null; showRide(); },
  rodeall() { const K = new Set(ride.keys); for (const e of net.edges) if (K.has(e.key) && e.k !== 'R') S.ridden[e.key] = 1; save(); paintRode(); toast('Marked as ridden.'); redo(rateSheet); },
  stateway() { S.opts.state = true; save(); for (const x of picks) x.way = null; if (way(ride) && ride.drive !== undefined) ride.drive = ride.way.there.minutes; showRide(); },
  stateon() { S.opts.state = true; save(); roll(lastFrom, false, lastPlace); },
  unride() { if (!confirm('Clear every trail marked as ridden?')) return; S.ridden = {}; cover = new Map(); save(); paintRode(); savedSheet(); },
  forget() { if (!confirm('Forget what your ratings taught the ride picker?')) return; S.taste = { ...DEF.taste }; S.like = {}; save(); savedSheet(); }, gpx() { gpx(rideName(ride), ride.P); },
  ridden() { const ids = wholeTrail(net, sel), on = ids.every(j => ridden(net.edges[j])); for (const j of ids) { const e = net.edges[j]; if (on) { delete S.ridden[e.key]; for (const k of e.was || []) delete S.ridden[k]; } else S.ridden[e.key] = 1; } save(); paintRode(); showTrail(sel); },
  async way(b) { b.disabled = true; b.textContent = 'Finding the way…'; if (await findMe() && await loadStreets()) { origin = gps.p; S.opts.center = false; const r = ride; if (!way(r)) toast('No street route from here to that trail. Use Directions instead.'); } showRide(!ride.way); },
  nearplace(b) { const p = data.pts[b.dataset.v]; b.disabled = true; b.textContent = 'Looking…'; setTimeout(async () => { await roll([p[2], p[3]], false, p[1]); if (mode === 'place') { b.disabled = false; b.textContent = 'Find a ride near here'; } }, 30); },
  here() { const e = net.edges[sel]; setSrc('sel', []); roll(e.P[0]); }, edit: editTrail, editdone() { sel === null ? close() : showTrail(sel); },
  setk(b) { override({ k: b.dataset.v }); editTrail(); }, setd(b) { override({ d: +b.dataset.v }); editTrail(); },
  gone() { const e = net.edges[sel]; if (e.src === 'Y') { if (!confirm('Delete this trail?')) return; S.mine = S.mine.filter(t => t.id !== e.id); save(); rebuild(); } else override({ gone: 1 }); mode = ''; sel = null; setSrc('sel', []); $('#sheet').hidden = true; toast(e.src === 'Y' ? 'Trail deleted.' : 'Hidden. The ride picker won’t use it.'); },
  undo() { draw.P.pop(); paintDraw(); }, async rec() { try { await locate(); } catch (e) { return toast(e.message); } draw.P = []; draw.parts = []; draw.rec = true; follow = true; gpsBtn(); awake(true); drawSheet(); map.easeTo({ center: gps.p, zoom: 15.5 }); }, drawn: nameDraw, dset(b) { draw.name = $('#dn').value; draw[b.dataset.o] = b.dataset.v; nameDraw(); }, dsave: saveDraw,
  openride(b) { ride = structuredClone(S.rides.find(r => r.id === b.dataset.id)); ride.minutes *= (ride.pm || 1) / paceOf(ride.vehicle); ride.pm = paceOf(ride.vehicle); picks = [ride]; origin = null; showRide(); }, joinup(b) { const t = S.mine.find(t => t.id === b.dataset.id); if (!t) return; joinUp(t, gapsOf(t)); if (mode === 'nav') { toast('Connected.'); return goTo(); } const e = net.edges.find(e => e.id === t.id); showTrail(e.i); }, openmine(b) { const e = net.edges.find(e => e.id === b.dataset.id); showTrail(e.i, true); },
  del(b) { if (!confirm('Delete this?')) return; S.rides = S.rides.filter(r => r.id !== b.dataset.id); const n = S.mine.length; S.mine = S.mine.filter(t => t.id !== b.dataset.id); save(); if (S.mine.length !== n) rebuild(); savedSheet(); },
  backup() { share(new File([JSON.stringify({ app: 'caliche', at: new Date().toISOString(), mine: S.mine, rides: S.rides, over: S.over, ridden: S.ridden, rv: S.rv, like: S.like, taste: S.taste, pace: S.pace, blocks: S.blocks, gas: S.gas })], 'caliche-backup.json', { type: 'application/json' })); }, restore() { $('#file').click(); },
  block(b) { block(b.dataset.v); }, unblock(b) { S.blocks = S.blocks.filter(x => x.id !== b.dataset.id); save(); const at = net.edges[sel].P[0]; rebuild(); sel = null; const e = net.edges.find(e => !e.gone && dist(e.P[0], at) < 1) || net.edges.reduce((m, e) => { const d = onLine(e.P, at).d; return d < m.d ? { d, i: e.i } : m; }, { d: Infinity }); showTrail(e.i); toast('Open again. Rides can use it.'); },
  resume, enough, scrap() { if (!confirm('Throw away this recording?')) return; draw = null; live(true); close(); }, savemap, forgetpace() { if (!confirm('Go back to my guesses for ride times?')) return; S.pace = setPace({}); save(); savedSheet(); },
  base(b) { setBase(b.dataset.v); const t = $('#sheet').scrollTop; layerSheet(); $('#sheet').scrollTop = t; }, offline
};
document.addEventListener('click', e => { const b = e.target.closest('[data-a]'); if (b && ACT[b.dataset.a]) ACT[b.dataset.a](b); });
$('#sheet').addEventListener('input', e => { if (e.target.id === 'dr') { S.opts.minutes = +e.target.value; $('#dv').textContent = dur(S.opts.minutes); save(); } if (e.target.id === 'gr') { const f = +e.target.value; Object.assign(S.gas, { left: TANK * f / 100, since: null, low: f < 10 ? 2 : f < 25 ? 1 : 0 }); $('#gv').textContent = f + '%'; $('.tank i').style.width = f + '%'; save(); gasBtn(); if (going) progress(0); else if (roam) roaming(); } });
$('#sheet').addEventListener('change', e => {
  const t = e.target; if (t.dataset.c) { t.checked ? delete S.hide[t.dataset.c] : S.hide[t.dataset.c] = 1; save(); paintNet(); }
  else if (t.dataset.l) { t.checked ? delete S.hide[t.dataset.l] : S.hide[t.dataset.l] = 1; save(); showPlaces(); }
  else if (t.dataset.t === 'land') { S.land = t.checked; save(); map.setLayoutProperty('land', 'visibility', S.land ? 'visible' : 'none'); }
  else if (t.dataset.t) { S.opts[t.dataset.t] = t.checked; save(); if (t.dataset.t === 'center') redo(rideSheet); }
});
$('#file').onchange = e => { if (e.target.files[0]) restore(e.target.files[0]); e.target.value = ''; };
$('#x').onclick = close; $('#b-ride').onclick = rideSheet; $('#b-draw').onclick = startDraw; $('#b-saved').onclick = savedSheet; $('#b-gps').onclick = gpsTap; $('#b-out').onclick = wayOut; $('#b-gas').onclick = $('#r-gas').onclick = () => { ask = false; mode === 'gas' ? close() : gasSheet(); }; $('#b-stuck').onclick = stuck; $('#b-voice').onclick = () => { S.mute = !S.mute; save(); voiceBtn(); if (S.mute) { try { speechSynthesis.cancel(); } catch { } toast('Voice off.'); } else { say('Voice on.'); toast('Voice on.'); } };
$('#b-layers').onclick = () => { if (mode === 'draw') return toast('Finish or close your drawing first.'); if (mode === 'layers') return close(); if (sel !== null) { sel = null; setSrc('sel', []); } if (!going) clearRide(); layerSheet(); };
$('#b-north').onclick = () => map.easeTo({ bearing: 0, pitch: 0 }); $('#q').oninput = search; $('#q').onfocus = search;
$('#q').onkeydown = e => { if (e.key === 'Enter') $('#hits button')?.click(); };
document.addEventListener('keydown', e => { if (e.key === 'Escape' && mode) close(); });

(async () => {
  try { data = await (await fetch('data/trails.json')).json(); } catch { document.body.insertAdjacentHTML('beforeend', '<div class="note" style="position:fixed;inset:auto 16px 120px;z-index:9">The trail data didn’t load. Check your connection and reopen the app.</div>'); return; }
  net = new Network(data); net.rebuild(S.mine, S.over, S.blocks);
  await Promise.race([document.fonts.load('600 16px Barlow'), new Promise(r => setTimeout(r, 1500))]);
  map = new ML.Map({ container: 'map', style: style(), center: [-106.82, 32.32], zoom: innerWidth < 760 ? 9.6 : 10.3, minZoom: 8, maxZoom: 19, maxBounds: [[-108.2, 31.2], [-105.4, 33.5]], attributionControl: false, fadeDuration: 120 });
  map.addControl(new ML.AttributionControl({ compact: true }), 'bottom-right'); map.addControl(new ML.ScaleControl({ unit: 'imperial', maxWidth: 110 }), 'bottom-left');
  const shutInfo = () => document.querySelector('.maplibregl-ctrl-attrib')?.classList.remove('maplibregl-compact-show');
  map.once('style.load', () => { map.addImage('arrow', arrow()); for (const k of [...Object.keys(PLACES), 'no']) map.addImage(k, badge(k)); paintNet(); gasBtn(); offerLive(); shutInfo(); map.once('idle', shutInfo); });
  map.on('dragstart', () => { if (follow) { follow = false; gpsBtn(); } $('#hits').hidden = true; });
  map.on('rotate', () => { const b = map.getBearing(), n = $('#b-north'); n.hidden = Math.abs(b) < 1; n.firstElementChild.style.transform = `rotate(${-b}deg)`; });
  map.on('click', e => {
    $('#hits').hidden = true; $('#q').blur();
    if (draw && mode !== 'live') { if (!draw.rec && !$('#dn')) { draw.P.push(e.lngLat.toArray()); paintDraw(); } return; }
    if (going || roam || mode === 'ride' || mode === 'live' || mode === 'there') return;
    const q = [e.point.x, e.point.y]; let hit = null;   // a place wins if you tapped right on its icon
    for (const x of map.queryRenderedFeatures([[q[0] - 14, q[1] - 14], [q[0] + 14, q[1] + 14]], { layers: Object.values(PLACES).flatMap(v => v[1]) })) { const c = map.project(x.geometry.coordinates), d = Math.hypot(c.x - q[0], c.y - q[1]); if (d < 24 && (!hit || d < hit.d)) hit = { d, i: x.properties.i }; }
    const stop = map.queryRenderedFeatures([[q[0] - 14, q[1] - 14], [q[0] + 14, q[1] + 14]], { layers: ['blocks'] })[0]; if (stop) { const b = S.blocks[stop.properties.i], e = net.edges.find(e => e.bid === b.id); if (e) return showTrail(e.i); }
    if (hit) { showPlace(hit.i); const top = innerWidth >= 760 ? innerHeight : innerHeight - $('#sheet').offsetHeight; if (q[1] > top - 40) map.panBy([0, q[1] - Math.max(130, top * .55)], { duration: 350 }); return; }
    const f = map.queryRenderedFeatures([[q[0] - 16, q[1] - 16], [q[0] + 16, q[1] + 16]], { layers: ['net', 'foot', 'found', 'closed'] });
    const p = e.lngLat.toArray(); let b = null; for (const i of new Set(f.map(x => x.properties.i))) { const E = net.edges[i]; if (hid(E) && !ridden(E)) continue; const c = [0]; for (let k = 1; k < E.P.length; k++) c.push(0); const d = closest(E.P, c, p, -1, 1).d; if (!b || d < b.d) b = { d, i }; }
    if (b) {
      showTrail(b.i, false, p); const top = innerWidth >= 760 ? innerHeight : innerHeight - $('#sheet').offsetHeight;
      if (q[1] > top - 40) map.panBy([0, q[1] - Math.max(130, top * .55)], { duration: 350 });   // keep the tapped trail above the sheet
    } else if (mode) close(); else if (p[0] > BOX[0] && p[0] < BOX[2] && p[1] > BOX[1] && p[1] < BOX[3]) showSpot(p);
  });
  window.caliche = { map, get net() { return net; }, get ride() { return ride; }, get gps() { return gps; }, get picks() { return picks; }, get going() { return going; }, get roam() { return roam; }, get found() { return found; }, fuel, sunset, S };
  if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => { });
})();
