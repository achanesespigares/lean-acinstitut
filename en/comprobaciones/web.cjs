// web.cjs · recorre la web inglesa entera a dos anchos: abre cada página, lleva cada visualizador hasta el final y busca errores,
// desbordes, enlaces que no llevan a ningún sitio y español en pantalla; pasa el laboratorio entero en sus dos vistas, con sus botones y
// sus teclas, y mira la cabecera de 320 a 1440 px, de 5 en 5. Con la web servida (python3 -m http.server 8123, desde _build/html):
//     node en/comprobaciones/web.cjs [http://localhost:8123/en]
const { chromium } = require('playwright');
const fs = require('fs');
const S = __dirname, BASE = process.argv[2] || 'http://localhost:8123/en';
const ES = /\b(el|la|los|las|una|unos|que|para|con|por|está|este|esta|más|como|cuando|línea|paso|pasos|siguiente|todavía|nueva|cambia|meta|metas|prueba|táctica|también|del|se|su|sus|página|proyectar)\b/gi;
let mal = 0;
const lee = () => { const t = [document.body.innerText, document.title]; const rec = r => r.querySelectorAll('*').forEach(e => {
  for (const a of ['title', 'aria-label', 'alt', 'placeholder']) if (e.getAttribute(a)) t.push(e.getAttribute(a));
  if (e.shadowRoot) { t.push([...e.shadowRoot.children].filter(x => x.tagName !== 'STYLE').map(x => x.innerText || '').join('\n')); rec(e.shadowRoot); } }); rec(document); return t.join('\n'); };
const español = t => [...new Set(t.split('\n'))].filter(x => (x.replace(/Mirar y ver|cómo piensa tu código/g, '').match(ES) || []).length >= 2 || x.trim() !== 'Español' && /[¿¡«»ñ]|\bProyectar\b/.test(x)).slice(0, 6);
(async () => {
  const b = await chromium.launch(), enlaces = new Map(), ids = new Map();
  for (const ancho of [1280, 390]) {
    const ctx = await b.newContext({ viewport: { width: ancho, height: 900 }, deviceScaleFactor: 1 });
    const p = await ctx.newPage(), errores = [];
    p.on('pageerror', e => errores.push('pageerror: ' + e.message.slice(0, 160)));
    p.on('console', m => { if (m.type() === 'error' && !/ERR_(CERT|TUNNEL|CONNECTION|NAME|BLOCKED|FAILED|INVALID)/.test(m.text())) errores.push('console: ' + m.text().slice(0, 160)); });
    p.on('response', r => { if (r.status() >= 400 && r.url().includes('localhost')) errores.push(r.status() + ' ' + r.url()); });
    const paginas = ['', ...fs.readdirSync(S + '/../chapters').filter(f => f.endsWith('.md')).sort().map(f => 'chapters/' + f.replace(/^\d+-|\.md$/g, ''))];
    for (const u of paginas) {
      errores.length = 0;
      const resp = await p.goto(BASE + '/' + u, { waitUntil: 'load' });
      await p.waitForTimeout(900);
      const n = await p.locator('.lm-sigue').count();                   // están en shadow DOM: Playwright los atraviesa
      let pasos = 0, textos = '', falla = resp.status() >= 400 ? ' ' + resp.status() : '';
      for (let i = 0; i < n; i++) {
        const r = await p.locator('.lm-sigue').nth(i).evaluate(el => {
          const caja = el.closest('.lm'), t = []; let k = 0, sale = 0;
          const coge = () => { t.push(caja.innerText); sale += caja.scrollWidth > caja.clientWidth + 1; };
          coge(); while (!el.disabled && k < 500) { el.click(); k++; coge(); }
          return { k, fin: el.disabled, sale, t: t.join('\n'), real: caja.querySelector('.lm-real').href };
        });
        pasos += r.k; textos += '\n' + r.t;
        if (!r.fin) falla += ` visor ${i + 1} no llega al final`;
        if (r.sale) falla += ` visor ${i + 1} se sale de su caja`;
        if (!r.real.startsWith('https://live.lean-lang.org/#project=mathlib-stable&code=')) falla += ` visor ${i + 1}: enlace al editor`;
      }
      if (n && u !== 'chapters/lab') {
        const bot = await p.locator('.lm-sigue').first().evaluate(async el => {
          const caja = el.closest('.lm'), q = c => caja.querySelector(c), c = () => q('.lm-cuenta').textContent;
          q('.lm-reinicia').click(); const a = c(); el.click(); const b = c(); q('.lm-atras').click(); const d = c();
          q('.lm-play').click(); const e = q('.lm-play').textContent; await new Promise(r => setTimeout(r, 1600)); const f = c(); if (q('.lm-play').textContent === 'Pause') q('.lm-play').click(); const g = q('.lm-play').textContent;
          return /^Step 0 of/.test(a) && /^Step 1 of/.test(b) && a === d && e === 'Pause' && /^Step 1 of/.test(f) && g === 'Play';
        });
        if (!bot) falla += ' los botones no van';
      }
      if (u === 'chapters/lab') {
        const r = await p.locator('.lb').evaluate(async lb => {
          const q = s => lb.querySelector(s), espera = ms => new Promise(r => setTimeout(r, ms)), mal = [], t = []; let pasos = 0;
          for (let i = 0; i < 200 && !q('.lb-tit').textContent; i++) await espera(20);
          const sel = q('.lb-sel'), ids = [...sel.options].map(o => o.value);
          for (const id of ids) {
            const antes = q('.lb-codigo').textContent; sel.value = id; sel.dispatchEvent(new Event('change', { bubbles: true }));
            for (let i = 0; i < 100 && q('.lb-codigo').textContent === antes; i++) await espera(5);
            for (const v of ['panel', 'pelicula']) {
              if (q('.lb-sw').hidden) { if (v === 'pelicula') continue; } else q(`.lb-sw [data-v=${v}]`).click();
              q('.lb-reinicia').click(); let k = 0;
              const coge = () => { t.push(lb.innerText); if (lb.scrollWidth > lb.clientWidth + 1) mal.push(id + ' (' + v + ') se sale'); };
              coge(); while (!q('.lb-sigue').disabled && k < 200) { q('.lb-sigue').click(); k++; coge(); }
              pasos += k; if (!q('.lb-sigue').disabled) mal.push(id + ' no llega al final');
            }
          }
          return { pasos, mal: [...new Set(mal)].slice(0, 6), t: [...new Set(t.join('\n').split('\n'))].join('\n'), n: ids.length };
        });
        pasos = r.pasos; textos = r.t; falla += r.mal.join(' '); if (r.n !== 139) falla += ' ejemplos ' + r.n;
        // un ejemplo por su dirección, los fotogramas, las teclas y el enlace al libro
        await p.goto(BASE + '/chapters/lab#rewriting-1'); await p.reload(); await p.locator('.lb-tit').filter({ hasText: /\S/ }).waitFor();
        const cuenta = () => p.locator('.lb-cuenta').textContent(), dice = [];
        await p.waitForTimeout(400); dice.push(await p.locator('.lb-tit').textContent());
        for (const tecla of ['ArrowRight', 'ArrowRight', 'ArrowLeft', 'End', 'Home', 'v', 'ArrowRight', 'v', 'p']) { await p.keyboard.press(tecla); dice.push(tecla + ': ' + await cuenta()); }
        dice.push(await p.locator('.lb-play').textContent()); await p.keyboard.press('p');
        if (dice.join('|') !== 'Swapping equals for equals|ArrowRight: Step 1 of 4|ArrowRight: Step 2 of 4|ArrowLeft: Step 1 of 4|End: Step 4 of 4|Home: Step 0 of 4|v: Step 0 of 4|ArrowRight: Step 1 of 4|v: Step 1 of 4|p: Step 1 of 4|Pause') falla += ' teclas: ' + dice.join('|');
        await p.locator('.lb-libro').click(); await p.waitForTimeout(700);
        if (!/\/chapters\/rewriting\/?#id-1-/.test(p.url())) falla += ' «In the book» lleva a ' + p.url();
        await p.goto(BASE + '/' + u, { waitUntil: 'load' }); await p.waitForTimeout(900);
      }
      const vacios = await p.evaluate(() => { const h = []; const rec = r => r.querySelectorAll('*').forEach(e => { if (e.shadowRoot) { h.push(e.shadowRoot.textContent.trim().length); rec(e.shadowRoot); } }); rec(document); return h.filter(x => x < 40).length; });
      const desborde = await p.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      const esp = español(textos + '\n' + await p.evaluate(lee));
      if (ancho === 1280) {
        ids.set(new URL(p.url()).pathname.replace(/\/$/, ''), await p.evaluate(() => [...document.querySelectorAll('[id]')].map(e => e.id)));
        for (const h of await p.evaluate(() => [...document.querySelectorAll('a[href]')].map(a => a.href))) if (!enlaces.has(h)) enlaces.set(h, u);
        // «A fondo»: con la ruta base se esconde
        const af = p.locator('.afondo').first();
        if (await af.count()) { const ve = () => af.isVisible(); const a = await ve(); const bts = p.locator('button', { hasText: /Core route/ }).first(); if (await bts.count()) { await bts.click(); await p.waitForTimeout(150); const c = await ve(); await p.locator('button', { hasText: /Whole book/ }).first().click(); await p.waitForTimeout(150); if (!a || c || !await ve()) falla += ' el cambio de ruta no va'; } }
      }
      if (desborde > 0 || falla || vacios || errores.length || esp.length) mal++;
      console.log(ancho, u || '(portada)', 'visores', n, 'pasos', pasos, desborde > 0 ? 'DESBORDA ' + desborde : '', falla, vacios ? 'vacíos ' + vacios : '', [...new Set(errores)].slice(0, 3).join(' | '), esp.length ? '\n    ES? ' + esp.map(x => x.slice(0, 140)).join('\n    ES? ') : '');
    }
    await ctx.close();
  }
  // los enlaces de dentro: la página existe y, si llevan a un apartado, el apartado también
  const raiz = new URL(BASE).origin, rotos = []; let dentro = 0; const fuera = new Set();
  for (const [h, de] of enlaces) {
    const x = new URL(h);
    if (x.origin !== raiz) { fuera.add(h); continue; }
    dentro++; const pag = ids.get(x.pathname.replace(/\/$/, ''));
    if (!pag) { const r = await (await b.newContext()).request.get(h.split('#')[0]); if (!r.ok()) rotos.push(`${de}: ${h}`); }
    else if (x.hash && x.hash.length > 1 && !pag.includes(decodeURIComponent(x.hash.slice(1)))) rotos.push(`${de}: ${h}`);
    if (!x.pathname.startsWith(new URL(BASE).pathname)) rotos.push(`${de}: se sale de la edición en inglés: ${h}`);
  }
  mal += rotos.length;
  console.log(`enlaces de dentro: ${dentro}; rotos: ${rotos.length}`, rotos.slice(0, 10).join('\n   '));
  console.log('enlaces de fuera:', [...fuera].filter(h => !h.includes('live.lean-lang.org/#')).join(' '));
  // la cabecera, de 320 a 1440 px
  const p = await b.newPage(), malos = [];
  for (const u of ['', 'chapters/exercise-maker']) {
    await p.goto(BASE + '/' + u, { waitUntil: 'load' }); await p.waitForTimeout(800);
    for (let w = 320; w <= 1440; w += 5) {
      await p.setViewportSize({ width: w, height: 800 }); await p.waitForTimeout(25);
      const r = await p.evaluate(() => { const d = document.documentElement, c = [...document.querySelectorAll('.myst-top-nav a, .myst-top-nav button, .myst-top-nav-bar a, .myst-top-nav-bar button')].filter(x => x.offsetParent);
        const f = c.map(x => x.getBoundingClientRect()).filter(x => x.width); let montados = 0;
        for (let i = 0; i < f.length; i++) for (let j = i + 1; j < f.length; j++) if (!c[i].contains(c[j]) && !c[j].contains(c[i]) && f[i].left < f[j].right - 2 && f[j].left < f[i].right - 2 && f[i].top < f[j].bottom - 2 && f[j].top < f[i].bottom - 2) montados++;
        return { sale: d.scrollWidth > d.clientWidth, fuera: f.some(x => x.right > d.clientWidth + 1 || x.left < -1), montados, n: f.length }; });
      if (r.sale || r.fuera || r.montados || !r.n) malos.push(`${u || 'portada'} ${w}: ${JSON.stringify(r)}`);
    }
  }
  if (malos.length) mal++;
  console.log('cabecera:', malos.length ? malos.length + ' anchos mal: ' + malos.slice(0, 6).join(' · ') : 'bien de 320 a 1440 px');
  await b.close();
  console.log(mal, 'cosas que mirar');
  process.exitCode = mal ? 1 : 0;
})();
