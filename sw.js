// App files: newest when online (always checked with the server, never the browser's own cache), saved copy when not. Map pictures: saved copy first.
const APP = 'caliche-app-3', TILES = 'caliche-tiles';
const FILES = ['./', 'index.html', 'style.css', 'app.js', 'graph.js', 'data/trails.json', 'data/streets.json', 'data/land.png', 'manifest.webmanifest', 'vendor/maplibre-gl.mjs', 'vendor/maplibre-gl-worker.mjs', 'vendor/maplibre-gl-shared.mjs', 'vendor/maplibre-gl.css', 'fonts/barlow-latin-400-normal.woff2', 'fonts/barlow-latin-500-normal.woff2', 'fonts/barlow-latin-600-normal.woff2', 'fonts/barlow-latin-700-normal.woff2', 'fonts/barlow-condensed-latin-600-normal.woff2', 'fonts/barlow-condensed-latin-700-normal.woff2', 'icons/icon-180.png', 'icons/icon-192.png'];
self.addEventListener('install', e => e.waitUntil(caches.open(APP).then(c => c.addAll(FILES.map(f => new Request(f, { cache: 'reload' })))).then(() => self.skipWaiting())));
self.addEventListener('activate', e => e.waitUntil(caches.keys().then(k => Promise.all(k.filter(n => n.startsWith('caliche-app') && n !== APP).map(n => caches.delete(n)))).then(() => self.clients.claim())));
self.addEventListener('fetch', e => {
  const r = e.request, u = new URL(r.url); if (r.method !== 'GET') return;
  if (u.hostname.endsWith('nationalmap.gov')) {
    e.respondWith(caches.open(TILES).then(async c => { const hit = await c.match(r.url); if (hit) return hit; const res = await fetch(r); if (res.ok) c.put(r.url, res.clone()); return res; }));
  } else if (u.origin === location.origin) {
    e.respondWith((async () => {
      const c = await caches.open(APP), old = await c.match(r, { ignoreSearch: true });
      const net = fetch(r.url, { cache: 'no-cache' }).then(res => { if (res.ok) c.put(r, res.clone()); return res; });
      if (!old) return net;
      net.catch(() => {});
      return Promise.race([net.catch(() => old), new Promise(d => setTimeout(() => d(old), 2500))]);
    })());
  }
});
