// narra.cjs · recorre cada visualizador paso a paso, en los dos idiomas, y el laboratorio en sus dos vistas, y guarda todo lo que se lee.
//
//   python3 en/construye.py && node herramientas/laboratorio.mjs --sin-red     (los dos índices del laboratorio)
//   node en/comprobaciones/narra.cjs SALIDA.txt [FRASES.txt]
//
// Avisa de lo que parece español y de un «undefined» en pantalla, y compara con el español: los mismos pasos, las mismas metas pintadas,
// los mismos números y los mismos botones. SALIDA.txt lleva todo; FRASES.txt, cada frase de la explicación una sola vez.
const { chromium } = require("playwright");
const fs = require("fs"), path = require("path"), http = require("http");
const EN = path.resolve(__dirname, ".."), RAIZ = path.dirname(EN), OBRA = path.join(EN, "_obra");
const [salida, frases] = process.argv.slice(2);
const RAROS = /[áéíóúñÁÉÍÓÚÑ¿¡«»]/, PALABRAS = /\b(el|la|los|las|del|una|unos|que|para|con|por|está|esta|este|sin|más|como|cuando|línea|paso|pasos|siguiente|meta|metas|prueba|táctica|raya|cierra|cambia|nueva|antes|tras|inicio|se|su|sus|también|un|en|es)\b/;
// lo que cambia a propósito: el SOS del libro de Sage en inglés
const CIFRAS = { "27-rsa-7": [["302630", "292529"], ["705788091757", "250391786898"]] };
(async () => {
  const srv = http.createServer((q, r) => {
    const u = decodeURIComponent(q.url.split("?")[0]), f = u.startsWith("/es/") ? path.join(RAIZ, u.slice(4)) : path.join(OBRA, u.slice(4));
    fs.readFile(f, (e, b) => { r.writeHead(e ? 404 : 200, { "Content-Type": f.endsWith("mjs") ? "text/javascript" : f.endsWith("json") ? "application/json" : "text/html" }); r.end(e ? "" : b); });
  }).listen(0);
  const base = "http://127.0.0.1:" + srv.address().port;
  const nav = await chromium.launch(), pag = await nav.newPage({ viewport: { width: 1280, height: 900 } });
  await pag.goto(base + "/en/index.md").catch(() => {});
  const lee = carpeta => fs.readdirSync(carpeta).filter(f => /^\d\d/.test(f)).sort().flatMap(cap =>
    [...fs.readFileSync(path.join(carpeta, cap), "utf8").matchAll(/```\{anywidget\} \.\.\/widgets\/metas\.mjs\n(.*?)\n\s*```/gs)].map(m => JSON.parse(m[1])));
  const ES = lee(path.join(RAIZ, "capitulos")), IN = lee(path.join(EN, "chapters"));
  const recorre = (raiz, d) => pag.evaluate(async ([base, d]) => {
    const { default: w } = await import(base + "/widgets/metas.mjs");
    const el = document.createElement("div"); document.body.innerHTML = ""; document.body.appendChild(el);
    const datos = { config: d.config, archivo: d.archivo };
    w.render({ model: { get: k => datos[k] }, el });
    for (let i = 0; i < 100 && !el.querySelector(".lm-sigue"); i++) await new Promise(r => setTimeout(r, 20));
    if (!el.querySelector(".lm-sigue")) return { error: el.textContent };
    const q = s => el.querySelector(s), t = s => q(s) ? q(s).innerText.replace(/\s*\n\s*/g, " | ") : "", pasos = [];
    const foto = () => pasos.push({ cuenta: q(".lm-cuenta").textContent, narr: q(".lm-narr").innerText, panel: t(".lm-antes-bloque") + " ⇒ " + t(".lm-ahora-tit") + ": " + t(".lm-ahora"), num: t(".lm-num"), donde: t(".lm-donde"), con: t(".lm-consola"),
      forma: ["lm-meta", "caso", "hip", "nueva", "obj", "cambia", "solo", "lm-hecho", "lm-cadena", "lm-sorry", "lm-tapado", "lm-siguen", "activa", "hecha", "tac", "actual", "error", "aviso", "info"].map(c => el.querySelectorAll("." + c).length).join(",") + "," + el.querySelectorAll("button:disabled").length,
      atr: [...el.querySelectorAll("[title],[aria-label]")].flatMap(x => ["title", "aria-label"].map(a => x.getAttribute(a) || "")).filter(Boolean).join(" · ") });
    foto();
    while (!q(".lm-sigue").disabled) { q(".lm-sigue").click(); foto(); }
    // y otra vez con la predicción: lo que se lee antes de destapar
    const pred = q(".lm-pred"); let tapado = "";
    if (pred.offsetParent) { q(".lm-reinicia").click(); pred.click(); q(".lm-sigue").click(); tapado = t(".lm-ahora") + " " + t(".lm-num"); pred.click(); }
    return { cab: t(".lm-cab") + " · " + t(".lm-idea") + " · " + t(".lm-teclas") + " · " + t(".lm-mandos") + " · " + [...el.querySelectorAll(".lm-barra, .lm-micro")].map(x => x.innerText).join(" · "), tapado, real: q(".lm-real").href, pasos };
  }, [base + raiz, d]);
  // frases en las que uno de los dos idiomas dice un número de más o lo escribe con letras, leídas una a una
  const LEIDOS = { "01-calculator-1": [2, 5], "01-calculator-2": [5], "04-goals-panel-4": [2], "06-implication-3": [1], "12-divisibility-5": [9], "27-rsa-6": [17] };
  let todo = "", mal = 0, n = 0; const vistos = [], unicas = new Map();
  const aviso = t => { mal++; if (vistos.length < 80) vistos.push(t.slice(0, 520)); };
  const mira = (donde, s, ref) => {
    if (/undefined|NaN|\[object/.test(s)) aviso(`${donde}: ${s}`);
    const m = s.match(RAROS) || s.replace(/\bsin \(|\.sin\b/g, "").match(PALABRAS); if (m) aviso(`${donde}, «${m[0]}»: ${s}`);
  };
  for (let i = 0; i < IN.length; i++) {
    const a = await recorre("/es", ES[i]), b = await recorre("/en", IN[i]), nombre = IN[i].archivo.replace(/^.*\/|\.json$/g, "");
    if (b.error || a.error) { aviso(nombre + " no se dibuja: " + (b.error || a.error)); continue; }
    if (a.pasos.length !== b.pasos.length) aviso(`${nombre}: ${a.pasos.length} pasos en español y ${b.pasos.length} en inglés`);
    if (!b.real.includes(encodeURIComponent("import Mathlib")) && a.real.includes(encodeURIComponent("import Mathlib"))) aviso(nombre + ": «Real Lean» no lleva el programa");
    todo += `\n════ ${nombre}\n${b.cab}\n${b.tapado}\n`;
    mira(nombre + ", cabecera", b.cab); mira(nombre + ", predicción", b.tapado);
    b.pasos.forEach((p, k) => {
      n++;
      todo += `▸ ${p.cuenta} · ${p.donde} · ${p.num} · ${p.narr}\n   ${p.panel}\n` + (p.con ? `   ${p.con}\n` : "");
      if (a.pasos[k] && a.pasos[k].forma !== p.forma) aviso(`${nombre}, paso ${k}: no se pinta lo mismo que en español: ${a.pasos[k].forma} / ${p.forma}`);
      const cambia = s0 => (CIFRAS[nombre] || []).reduce((x, [u, v]) => x.split(u).join(v), s0);
      const [na, nb] = [cambia(a.pasos[k].narr), p.narr].map(s => (s.replace(/(\d)[ ,](?=\d{3}\b)/g, "$1").replace(/\b(one goal|una meta)\b/gi, "1").match(/\d+([.,]\d+)?/g) || []).map(x => x.replace(",", ".")).sort().join(" "));
      if (na !== nb && !(LEIDOS[nombre] || []).includes(k)) aviso(`${nombre}, paso ${k}: no dice los mismos números: ${na} / ${nb}: ${p.narr}`);
      mira(`${nombre}, paso ${k}`, [p.narr, p.panel, p.num, p.donde, p.con, p.atr, p.cuenta].join(" ¦ "));
      p.narr.split(/(?<=[.:?!]) /).forEach(f => unicas.set(f.replace(/\d+/g, "#"), (unicas.get(f) || 0) + 1));
    });
  }
  // ── el laboratorio, en las dos vistas ──
  let nl = 0;
  for (const vista of ["panel", "pelicula"]) {
    const L = {};
    for (const [raiz, idioma] of [["/es", "es"], ["/en", "en"]]) L[idioma] = await pag.evaluate(async ([base, vista]) => {
      const { default: w } = await import(base + "/widgets/laboratorio.mjs");
      const el = document.createElement("div"); document.body.innerHTML = ""; document.body.appendChild(el);
      w.render({ model: { get: () => ({}) }, el });
      const q = s => el.querySelector(s), t = s => q(s) && !q(s).closest("[hidden]") ? q(s).innerText.replace(/\s*\n\s*/g, " | ") : "", espera = ms => new Promise(r => setTimeout(r, ms));
      for (let i = 0; i < 200 && !(q(".lb-tit") && q(".lb-tit").textContent); i++) await espera(20);
      q(`.lb-sw [data-v=${vista}]`).click();
      const sal = [], indice = q(".lb-lista").textContent;
      for (const a of [...el.querySelectorAll(".lb-lista a")]) {
        const antes = q(".lb-codigo").textContent; a.click();
        for (let i = 0; i < 100 && (q(".lb-codigo").textContent === antes || q('.lb-lista a[aria-current]') !== a); i++) await espera(5);
        const pasos = [], foto = () => pasos.push({ narr: t(".lb-narr"), ve: [".lb-cab", ".lb-idea", ".lb-cinta", ".lb-panel", ".lb-num", ".lb-tira", ".lb-foto-tit", ".lb-num2", ".lb-grande", ".lb-consola", ".lb-cuenta", ".lb-donde", ".lb-prueba", ".lb-mandos"].map(t).filter(Boolean).join(" ¦ "),
          atr: [...el.querySelectorAll("[title],[aria-label]")].flatMap(x => ["title", "aria-label"].map(k => x.getAttribute(k) || "")).filter(Boolean).join(" · "),
          forma: ["lb-meta", "hip", "nueva", "cambia", "sale", "obj", "d", "lb-ficha", "lb-hecho", "lb-cadena", "lb-sorry", "lb-foto", "lb-junta", "lb-chip", "activa", "hecha", "actual"].map(c => [...el.querySelectorAll("." + c)].filter(x => x.offsetParent).length).join(",") });
        foto(); while (!q(".lb-sigue").disabled) { q(".lb-sigue").click(); foto(); }
        let tapado = ""; const pred = q(".lb-pred");
        if (!pred.closest("label").hidden) { q(".lb-reinicia").click(); pred.click(); q(".lb-sigue").click(); tapado = t(".lb-narr") + " ¦ " + t(".lb-panel") + t(".lb-grande"); pred.click(); }
        sal.push({ id: a.dataset.id, libro: q(".lb-libro").getAttribute("href"), pasos, tapado });
      }
      return { indice, sal };
    }, [base + raiz, vista]);
    mira(`laboratorio, índice`, L.en.indice); todo += `\n════ laboratorio (${vista})\n${vista === "panel" ? L.en.indice : ""}\n`;
    if (L.es.sal.length !== L.en.sal.length) aviso(`laboratorio: ${L.es.sal.length} y ${L.en.sal.length} ejemplos`);
    L.en.sal.forEach((e, i) => {
      const s = L.es.sal[i]; todo += `\n── ${e.id} (${vista}) ${e.libro}\n${e.tapado}\n`;
      mira(`laboratorio ${e.id} (${vista}), predicción`, e.tapado);
      if (s.pasos.length !== e.pasos.length) aviso(`laboratorio ${e.id}: ${s.pasos.length} y ${e.pasos.length} pasos`);
      e.pasos.forEach((p, k) => { nl++; todo += `▸ ${p.narr}\n   ${p.ve}\n`;
        if (s.pasos[k] && s.pasos[k].forma !== p.forma) aviso(`laboratorio ${e.id} (${vista}), paso ${k}: no se pinta lo mismo: ${s.pasos[k].forma} / ${p.forma}`);
        mira(`laboratorio ${e.id} (${vista}), paso ${k}`, p.narr + " ¦ " + p.ve + " ¦ " + p.atr); });
    });
  }
  if (salida) fs.writeFileSync(salida, todo);
  if (frases) fs.writeFileSync(frases, [...unicas.keys()].join("\n"));
  console.log(`${IN.length} visualizadores, ${n} pasos; laboratorio: ${nl} pasos en dos vistas; ${mal} avisos`);
  console.log(vistos.join("\n"));
  await nav.close(); srv.close(); process.exitCode = mal ? 1 : 0;
})();
