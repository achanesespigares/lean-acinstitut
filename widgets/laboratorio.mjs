// laboratorio.mjs · Laboratorio de Lean de AC Institut (anywidget para MyST / Jupyter Book 2)
// Reúne las demostraciones de los capítulos y las reproduce táctica a táctica: el código con la táctica
// resaltada y el panel de metas con lo que cambia en cada paso (la hipótesis que aparece, la que se va,
// la expresión que reescribe rw, la meta que se cierra). Dos vistas: «Panel» y «Película».
// Todo es estático: las trazas las graba Lean al construir el libro (herramientas/trazar.py) y el índice
// lo escribe herramientas/laboratorio.mjs a partir de los capítulos (datos/laboratorio.json).
// Directiva:  {"config": {}}

const CLAVE_VISTA = "acinstitut-lean-lab-vista";
const EDITOR = "https://live.lean-lang.org/#project=";

const ESTILOS = `
.lb-raiz{ container-type:inline-size; margin:1.25rem 0; }
.lb{
  --acento:#7A1F36; --suave:#F6F0EE; --oscuro:#5A1628; --banda:#6B6B6B; --filete:#9A9A9A; --fila:#D4D4D4;
  --fondo:#F4F4F4; --sub:#333; --tinta:#111; --si:#2D5A48; --sisuave:#E8F1EC; --no:#8B2E2E; --nosuave:#F8E7E7; --cam:#8A6500; --camsuave:#FFF6DC;
  --titulo:"Montserrat","Helvetica Neue",Arial,sans-serif; --texto:"Arimo","Liberation Sans",Arial,sans-serif; --mono:"IBM Plex Mono",ui-monospace,Menlo,monospace;
  font:400 15px/1.55 var(--texto); color:var(--tinta); background:#fff;
  display:grid; grid-template-columns:200px minmax(0,1fr); gap:22px; padding:18px; border:1px solid var(--fila); border-radius:10px;
}
.lb *{ box-sizing:border-box; }
.lb p{ margin:0; }
/* índice de ejemplos */
.lb-indice{ border-right:1px solid var(--fila); padding-right:14px; min-width:0; }
.lb-sel{ display:none; width:100%; font:600 15px var(--titulo); padding:10px; border:1px solid var(--tinta); border-radius:8px; background:#fff; color:var(--tinta); }
.lb-lista{ max-height:calc(100vh - 140px); overflow-y:auto; position:sticky; top:84px; padding-right:2px; }
.lb-lista h3{ font:700 11px/1.3 var(--titulo); letter-spacing:.06em; text-transform:uppercase; color:var(--banda); margin:14px 0 4px; }
.lb-lista h3:first-child{ margin-top:2px; }
.lb-lista details{ margin:0 0 2px; }
.lb-lista summary{ cursor:pointer; list-style:none; padding:7px 6px; border-radius:6px; font:600 13.5px/1.3 var(--titulo); color:var(--tinta); display:flex; gap:6px; }
.lb-lista summary::-webkit-details-marker{ display:none; }
.lb-lista summary::before{ content:"▸"; color:var(--acento); flex:none; transition:transform .15s; }
.lb-lista details[open] > summary::before{ transform:rotate(90deg); }
.lb-lista summary:hover{ background:var(--fondo); }
.lb-lista summary .n{ color:var(--banda); font-weight:500; flex:none; }
.lb-lista details > a{ margin-left:14px; }
.lb-lista a{ display:block; padding:8px 9px; border-radius:6px; color:var(--tinta); text-decoration:none; font-size:14px; line-height:1.35; border-left:3px solid transparent; margin-bottom:2px; }
.lb-lista a:hover{ background:var(--fondo); }
.lb-lista a[aria-current]{ background:var(--suave); border-left-color:var(--acento); font-weight:700; }
.lb-af{ display:inline-block; font:700 9.5px/1 var(--titulo); letter-spacing:.04em; color:#fff; background:var(--tinta); border-radius:999px; padding:3px 6px; margin-left:4px; vertical-align:1px; }
/* zona principal */
.lb-main{ display:flex; flex-direction:column; gap:16px; min-width:0; }
.lb-cab{ display:flex; justify-content:space-between; align-items:baseline; gap:10px; flex-wrap:wrap; }
.lb-tit{ font:700 19px/1.25 var(--titulo); }
.lb-etq{ font:600 10.5px/1 var(--titulo); letter-spacing:.1em; text-transform:uppercase; color:var(--acento); border:1.5px solid var(--acento); border-radius:6px; padding:5px 8px; }
.lb-idea{ border-left:4px solid var(--acento); padding:2px 0 2px 12px; color:var(--sub); }
.lb-escena{ display:grid; grid-template-columns:minmax(0,1fr) minmax(0,1fr); gap:16px; align-items:start; }
.lb-col{ display:flex; flex-direction:column; gap:12px; min-width:0; }
.lb-caja{ border:2px solid var(--tinta); background:#fff; }
.lb-barra{ background:var(--acento); color:#fff; padding:6px 12px; font:600 10.5px/1.2 var(--titulo); letter-spacing:.12em; text-transform:uppercase; display:flex; justify-content:space-between; gap:8px; }
.lb-barra.negro{ background:var(--tinta); }
.lb-micro{ font:600 10.5px/1.2 var(--titulo); letter-spacing:.12em; text-transform:uppercase; color:var(--banda); margin:0 0 6px !important; }
pre.lb-codigo{ position:relative; margin:0; font:400 13.5px/1.8 var(--mono); overflow-x:auto; background:var(--fondo); padding:6px 0; border:0; border-radius:0; }
.lb .ln{ display:flex; white-space:pre; padding-right:12px; border-left:4px solid transparent; }
.lb .ln .no{ width:2.4ch; flex:none; text-align:right; color:var(--filete); margin:0 12px 0 6px; }
.lb .ln.activa{ border-left-color:var(--acento); background:var(--suave); }
.lb .ln.hecha .tx{ color:var(--sub); }
.lb .tac{ background:color-mix(in srgb,var(--acento) 16%,transparent); outline:1.5px solid var(--acento); border-radius:3px; }
.lb .kw{ color:var(--acento); font-weight:600; }
.lb .cm{ color:var(--banda); font-style:italic; }
/* cinta de tácticas */
.lb-cinta{ display:flex; flex-wrap:wrap; gap:6px; }
.lb-chip{ font:500 12.5px/1.3 var(--mono); border:1px solid var(--fila); background:#fff; border-radius:6px; padding:5px 8px; cursor:pointer; color:var(--sub); max-width:100%; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.lb-chip.hecha{ background:var(--fondo); color:var(--tinta); }
.lb-chip.actual{ background:var(--acento); color:#fff; border-color:var(--acento); }
/* panel de metas */
.lb-panel{ padding:10px 12px; display:flex; flex-direction:column; gap:10px; }
.lb-meta{ border:1px solid var(--fila); border-radius:6px; padding:8px 10px; font:400 13.5px/1.6 var(--mono); background:#fff; overflow-x:auto; }
.lb-meta .caso{ font:600 10.5px/1.2 var(--titulo); letter-spacing:.08em; text-transform:uppercase; color:var(--banda); margin-bottom:4px; }
.lb-meta .hip{ white-space:pre; }
.lb-meta .hip.nueva{ background:var(--sisuave); box-shadow:-6px 0 0 var(--si); }
.lb-meta .hip.cambia{ background:var(--camsuave); box-shadow:-6px 0 0 var(--cam); }
.lb-meta .hip.sale{ color:#8a8a8a; text-decoration:line-through; text-decoration-color:var(--no); }
.lb-meta .obj{ white-space:pre; margin-top:4px; padding-top:4px; border-top:1px dashed var(--fila); color:var(--acento); font-weight:600; }
.lb-meta .obj.solo{ margin-top:0; padding-top:0; border-top:0; }
.lb-meta .obj.cambia{ background:var(--camsuave); }
.lb-meta .viejo{ display:block; font-size:12px; font-weight:400; color:#777; }
.lb-m{ font:600 9.5px/1 var(--titulo); letter-spacing:.06em; text-transform:uppercase; padding:3px 5px; border-radius:4px; margin-left:8px; vertical-align:1px; color:#fff; }
.lb-m.mas{ background:var(--si); } .lb-m.cam{ background:var(--cam); } .lb-m.menos{ background:#8a8a8a; }
.lb ins.d{ background:#CFE6D8; color:var(--si); text-decoration:none; border-radius:3px; outline:1px solid var(--si); }
.lb del.d{ background:var(--nosuave); color:var(--no); text-decoration:line-through; border-radius:3px; }
.lb-hecho{ padding:10px 12px; border:1.5px solid var(--si); background:var(--sisuave); color:var(--si); font:600 14px/1.4 var(--titulo); border-radius:6px; }
.lb-sorry{ padding:10px 12px; border:1.5px solid #8a5a00; background:#fbf1dc; color:#6b4500; font:600 14px/1.4 var(--titulo); border-radius:6px; }
.lb-cadena{ padding:10px 12px; border:1.5px dashed var(--filete); font:500 14px/1.4 var(--titulo); border-radius:6px; }
.lb-tapado{ padding:14px; border:1.5px dashed var(--filete); color:var(--banda); text-align:center; font:600 14px/1.4 var(--titulo); border-radius:6px; }
.lb-resumen{ display:flex; flex-wrap:wrap; gap:6px; }
.lb-ficha{ font:600 12px/1.2 var(--titulo); padding:5px 9px; border-radius:999px; border:1.5px solid; }
.lb-ficha.mas{ color:var(--si); border-color:var(--si); background:var(--sisuave); }
.lb-ficha.menos{ color:#5e5e5e; border-color:#8a8a8a; background:#f3f3f3; }
.lb-ficha.cam{ color:#6b4e00; border-color:var(--cam); background:var(--camsuave); }
.lb-ficha.cierra{ color:#fff; border-color:var(--si); background:var(--si); }
.lb-ficha.parte{ color:var(--acento); border-color:var(--acento); background:var(--suave); }
.lb-narr{ min-height:4.4em; padding:10px 12px; background:var(--suave); border-left:4px solid var(--acento); }
.lb-narr code, .lb-idea code{ font:500 13.5px var(--mono); background:#fff; padding:0 3px; border-radius:3px; }
.lb-consola{ font:400 13.5px/1.6 var(--mono); background:var(--tinta); color:#f4f4f4; padding:8px 12px; white-space:pre-wrap; min-height:2.6em; }
.lb-consola .aviso{ color:#f0c674; } .lb-consola .error{ color:#ff8a8a; } .lb-consola .lin{ color:#9a9a9a; }
.lb-consola .actual{ background:#3a2a2f; box-shadow:-12px 0 0 #3a2a2f, 12px 0 0 #3a2a2f; }
/* película */
.lb-tira{ position:relative; display:flex; overflow-x:auto; padding:4px 2px 10px; scroll-snap-type:x proximity; }
.lb-foto{ flex:none; width:124px; border:1.5px solid var(--fila); border-radius:8px; background:#fff; padding:7px; cursor:pointer; scroll-snap-align:center; text-align:left; color:inherit; }
.lb-foto .num{ font:700 11px var(--titulo); color:var(--banda); }
.lb-foto .mini{ font:400 10.5px/1.35 var(--mono); color:var(--sub); white-space:pre; overflow:hidden; max-height:60px; margin-top:3px; }
.lb-foto .mini .o{ color:var(--acento); font-weight:600; }
.lb-foto.fin .mini{ color:var(--si); font:600 12px/1.3 var(--titulo); white-space:normal; }
.lb-foto.actual{ border-color:var(--acento); box-shadow:0 0 0 2px var(--acento); background:var(--suave); }
.lb-junta{ flex:none; width:50px; display:flex; flex-direction:column; align-items:center; justify-content:center; gap:3px; font:600 9px/1.1 var(--titulo); color:var(--banda); text-align:center; text-transform:uppercase; letter-spacing:.04em; }
.lb-junta .t{ font:600 10.5px var(--mono); color:var(--acento); text-transform:none; letter-spacing:0; max-width:50px; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.lb-junta .lin{ width:100%; height:2px; background:var(--fila); }
.lb-junta.hecha .lin{ background:var(--acento); }
.lb-rango{ width:100%; accent-color:var(--acento); margin:0; }
.lb-grande{ display:flex; flex-direction:column; gap:10px; padding:10px 12px; }
/* mandos */
.lb-mandos{ display:flex; gap:8px; align-items:center; flex-wrap:wrap; border-top:1px solid var(--fila); padding-top:12px; }
.lb-b{ font:600 14px/1 var(--titulo); color:var(--tinta); background:#fff; border:1px solid var(--tinta); border-radius:999px; padding:10px 15px; min-height:42px; cursor:pointer; text-decoration:none; display:inline-flex; align-items:center; gap:6px; }
.lb-b:hover{ background:var(--suave); }
.lb-b.prim{ background:var(--acento); border-color:var(--acento); color:#fff; }
.lb-b.prim:hover{ background:var(--oscuro); }
.lb-b:disabled{ opacity:.35; cursor:default; }
.lb-cuenta{ font:600 13px var(--titulo); color:var(--banda); }
.lb-sw{ display:flex; background:var(--suave); border-radius:999px; padding:4px; gap:4px; margin-left:auto; }
.lb-sw button{ font:700 13px/1 var(--titulo); min-height:36px; padding:0 13px; border:0; border-radius:999px; background:transparent; color:var(--acento); cursor:pointer; }
.lb-sw button[aria-pressed=true]{ background:var(--acento); color:#fff; }
.lb-toggle{ font-size:14px; display:inline-flex; gap:6px; align-items:center; }
.lb-teclas{ font-size:12px; color:var(--banda); flex-basis:100%; }
.lb-prueba{ display:flex; align-items:center; gap:10px 14px; flex-wrap:wrap; padding:12px 14px; border:1.5px dashed var(--acento); border-radius:8px; }
.lb-prueba p{ flex:1 1 260px; color:var(--sub); font-size:14px; }
.lb-libro{ font:600 14px var(--titulo); color:var(--acento); }
.lb-aviso{ font-size:13px; color:#6b4500; background:#fbf1dc; border-radius:6px; padding:8px 10px; }
.lb-cargando{ padding:24px; color:var(--banda); }
.lb a:focus-visible, .lb button:focus-visible, .lb select:focus-visible, .lb input:focus-visible{ outline:3px solid var(--acento); outline-offset:2px; }
.lb [hidden]{ display:none !important; }
/* pantallas estrechas: el índice pasa a ser un desplegable, y luego todo en una columna */
@container (max-width:860px){
  .lb{ grid-template-columns:minmax(0,1fr); gap:14px; }
  .lb-indice{ border:0; padding:0; } .lb-lista{ display:none; } .lb-sel{ display:block; }
}
@container (max-width:700px){
  .lb{ padding:12px; border-left:0; border-right:0; border-radius:0; }
  .lb-escena{ grid-template-columns:minmax(0,1fr); }
  .lb-mandos{ position:sticky; bottom:0; background:#fff; z-index:3; padding-bottom:10px; }
  .lb-sw{ margin-left:0; } .lb-teclas{ display:none; }
  /* en el móvil, solo lo imprescindible en la barra fija: volver al inicio está en la cinta («inicio») */
  .lb-reinicia, .lb-proy{ display:none !important; }
  .lb-mandos{ gap:6px; } .lb-b{ padding:9px 13px; }
}
.lb:fullscreen{ overflow:auto; margin:0; border-radius:0; font-size:19px; padding:24px 32px; grid-template-columns:minmax(0,1fr); }
.lb:fullscreen .lb-indice{ display:none; }
.lb:fullscreen pre.lb-codigo, .lb:fullscreen .lb-meta, .lb:fullscreen .lb-consola{ font-size:18px; }
.lb:fullscreen .lb-tit{ font-size:26px; }
.lb:fullscreen .lb-mandos{ position:sticky; bottom:0; background:#fff; padding:12px 0 16px; z-index:5; }
@media (prefers-reduced-motion:reduce){ .lb *{ scroll-behavior:auto !important; } }
`;

const PLANTILLA = `
<div class="lb-raiz"><div class="lb">
  <div class="lb-indice"><select class="lb-sel" aria-label="Elige una demostración"></select><nav class="lb-lista" aria-label="Demostraciones"></nav></div>
  <div class="lb-main">
    <div class="lb-cab"><span class="lb-tit"></span><span class="lb-etq"></span></div>
    <p class="lb-idea"></p>
    <div class="lb-escena">
      <div class="lb-col">
        <div class="lb-caja"><div class="lb-barra"><span>Prueba</span><span class="lb-donde"></span></div><pre class="lb-codigo" aria-label="Código de Lean"></pre></div>
        <div class="lb-cinta" role="group" aria-label="Tácticas: pulsa una para ir a ella"></div>
      </div>
      <div class="lb-col">
        <div class="lb-caja lb-vpanel"><div class="lb-barra negro"><span>Panel de metas</span><span class="lb-num"></span></div><div class="lb-panel"></div></div>
        <div class="lb-vpeli" hidden>
          <div class="lb-tira" role="group" aria-label="Fotogramas: el panel después de cada táctica"></div>
          <input type="range" class="lb-rango" min="0" value="0" aria-label="Paso">
          <div class="lb-caja" style="margin-top:12px"><div class="lb-barra negro"><span class="lb-foto-tit"></span><span class="lb-num2"></span></div><div class="lb-grande"></div></div>
        </div>
        <p class="lb-narr" aria-live="polite"></p>
        <div class="lb-cons-bloque"><p class="lb-micro">Mensajes de Lean</p><div class="lb-consola" aria-live="polite"></div></div>
      </div>
    </div>
    <div class="lb-mandos">
      <button type="button" class="lb-b lb-atras" aria-label="Paso anterior">◀</button>
      <button type="button" class="lb-b prim lb-sigue">Paso ▶</button>
      <button type="button" class="lb-b lb-play">Reproducir</button>
      <button type="button" class="lb-b lb-reinicia">Reiniciar</button>
      <button type="button" class="lb-b lb-proy" aria-pressed="false" title="Pantalla completa para proyectar en clase (tecla F)">Proyectar</button>
      <span class="lb-cuenta"></span>
      <div class="lb-sw" role="group" aria-label="Vista"><button type="button" data-v="panel">Panel</button><button type="button" data-v="pelicula">Película</button></div>
      <label class="lb-toggle"><input type="checkbox" class="lb-pred"> Modo predicción</label>
      <span class="lb-teclas">→ paso · ← atrás · P reproducir · Inicio y Fin · V cambiar de vista · F proyectar · Esc salir</span>
    </div>
    <div class="lb-prueba">
      <p>¿Y si cambias una táctica? Abre esta misma demostración en el editor oficial de Lean, en el navegador, y escribe la tuya.</p>
      <a class="lb-b lb-real" target="_blank" rel="noopener">Ahora inténtalo tú ↗</a>
      <a class="lb-libro">En el libro →</a>
    </div>
    <p class="lb-aviso" hidden></p>
  </div>
</div></div>`;

const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
// Markdown mínimo: `código`, **negrita** y *cursiva*, como en metas.mjs
const md = t => String(t).split("`").map((s, i) => i % 2 ? "<code>" + esc(s) + "</code>"
  : esc(s).replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>").replace(/\*([^*]+)\*/g, "<i>$1</i>")).join("");
const CLAVES = /\b(theorem|lemma|example|def|by|fun|have|show|from|calc|match|with|let|import|open|namespace|end|variable|section|if|then|else|at|using|Type|Prop)\b/g;
function colorea(linea) {
  const i = linea.indexOf("--");
  const codigo = i >= 0 ? linea.slice(0, i) : linea, com = i >= 0 ? linea.slice(i) : "";
  return esc(codigo).replace(CLAVES, '<span class="kw">$1</span>') + (com ? '<span class="cm">' + esc(com) + "</span>" : "");
}
const nombreTactica = t => (t.match(/^[A-Za-z_]+[!?]?/) || [""])[0];
const plural = (n, a, b) => n + " " + (n === 1 ? a : b);
const resumen = s => { const p = s.split("\n\n")[0].replace(/\s+/g, " ").trim(); return p.length > 90 ? p.slice(0, 88) + "…" : p; };

// Una meta como la escribe Lean → caso, hipótesis (nombres y tipo) y objetivo
function parteMeta(texto) {
  const lineas = texto.split("\n");
  let caso = null;
  if (lineas[0].startsWith("case ")) caso = lineas.shift().slice(5);
  const i = lineas.findIndex(l => l.startsWith("⊢ "));
  const hip = [];
  for (const l of (i >= 0 ? lineas.slice(0, i) : lineas)) {
    if (/^\s/.test(l) && hip.length) hip[hip.length - 1] += "\n" + l; else hip.push(l);
  }
  return {
    caso, obj: i >= 0 ? lineas.slice(i).join("\n") : "",
    hip: hip.map(h => { const j = h.indexOf(" : "); return { nombres: j >= 0 ? h.slice(0, j) : h, tipo: j >= 0 ? h.slice(j + 3) : "", texto: h }; }),
  };
}
// Diferencias pieza a pieza (identificadores, números, símbolos) entre dos expresiones
const piezas = s => s.match(/[\p{L}_][\p{L}\p{N}_'.₀-₉]*|\p{N}+|\s+|./gu) || [];
function difiere(a, b) {
  const A = piezas(a), B = piezas(b), n = A.length, m = B.length;
  if (n * m > 40000) return [{ t: a, k: "-" }, { t: b, k: "+" }];
  const T = Array.from({ length: n + 1 }, () => new Array(m + 1).fill(0));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) T[i][j] = A[i] === B[j] ? T[i + 1][j + 1] + 1 : Math.max(T[i + 1][j], T[i][j + 1]);
  const r = []; let i = 0, j = 0;
  while (i < n && j < m) {
    if (A[i] === B[j]) { r.push({ t: A[i], k: "=" }); i++; j++; }
    else if (T[i + 1][j] >= T[i][j + 1]) r.push({ t: A[i++], k: "-" }); else r.push({ t: B[j++], k: "+" });
  }
  while (i < n) r.push({ t: A[i++], k: "-" });
  while (j < m) r.push({ t: B[j++], k: "+" });
  return r;
}
const pintaDif = (d, lado) => d.filter(x => x.k === "=" || x.k === lado).map(x => x.k === "=" ? esc(x.t)
  : lado === "+" ? '<ins class="d">' + esc(x.t) + "</ins>" : '<del class="d">' + esc(x.t) + "</del>").join("");
const tipos = m => Object.fromEntries(m.hip.map(h => [h.nombres, h.tipo]));

function render({ model, el }) {
  el.innerHTML = '<p class="lb-cargando" style="font-family:Arimo,Arial,sans-serif;color:#6B6B6B">Cargando el laboratorio…</p>';
  let limpia = null, vivo = true;
  fetch(new URL("../datos/laboratorio.json", import.meta.url))
    .then(r => { if (!r.ok) throw new Error(r.status); return r.json(); })
    .then(I => { if (vivo) limpia = laboratorio(el, I); })
    .catch(e => { el.textContent = "No se ha podido cargar el laboratorio (" + e.message + ")."; console.error(e); });
  return () => { vivo = false; if (typeof limpia === "function") limpia(); };
}

function laboratorio(el, I) {
  el.innerHTML = "<style>" + ESTILOS + "</style>" + PLANTILLA;
  const q = s => el.querySelector(s), qa = s => el.querySelectorAll(s);
  const TACTICAS = I.tacticas || {}, ORDENES = I.ordenes || {};
  const EJ = [];   // todos los ejemplos, en orden, con su capítulo
  I.capitulos.forEach(c => c.ejemplos.forEach(e => EJ.push({ ...e, cap: c })));
  const enlace = ruta => new URL("../" + ruta, import.meta.url).href;

  // índice: lista (ordenador) y desplegable (móvil)
  let parteAnt = null;
  q(".lb-lista").innerHTML = I.capitulos.map(c => {
    const cab = c.parte && c.parte !== parteAnt ? "<h3>" + esc(c.parte) + "</h3>" : "";
    parteAnt = c.parte;
    return cab + '<details data-cap="' + esc(c.nombre) + '"><summary>' + (c.numero ? '<span class="n">' + c.numero + "</span>" : "") + "<span>" + esc(c.titulo) + "</span></summary>" + c.ejemplos.map(e =>
      '<a href="#' + esc(e.id) + '" data-id="' + esc(e.id) + '">' + esc(e.config.titulo || e.id) + (e.afondo ? '<span class="lb-af">A fondo</span>' : "") + "</a>").join("") + "</details>";
  }).join("");
  q(".lb-sel").innerHTML = I.capitulos.map(c => '<optgroup label="' + (c.numero ? c.numero + " · " : "") + esc(c.titulo) + '">' + c.ejemplos.map(e =>
    '<option value="' + esc(e.id) + '">' + esc(e.config.titulo || e.id) + (e.afondo ? " · A fondo" : "") + "</option>").join("") + "</optgroup>").join("");
  if (I.editor && I.editor.coincide === false) {
    q(".lb-aviso").hidden = false;
    q(".lb-aviso").textContent = "Aviso: el editor oficial usa ahora " + I.editor.lean + " y el libro " + I.editor.libro + ". Alguna demostración podría comportarse allí de otra forma.";
  }

  const cache = {};
  let E = null, D = null, L = [], P = [], M = [], F = [], N = 0, modoMsg = false, LM = [];
  let k = 0, oculto = false, timer = null;
  let vista = (() => { try { return localStorage.getItem(CLAVE_VISTA) === "pelicula" ? "pelicula" : "panel"; } catch (e) { return "panel"; } })();
  const pred = () => q(".lb-pred").checked;
  const estrecho = () => el.querySelector(".lb-raiz").clientWidth < 700;

  function elige(id, conHash) {
    const e = EJ.find(x => x.id === id) || EJ[0];
    para(); E = e; k = 0; oculto = false;
    qa(".lb-lista a").forEach(a => a.dataset.id === e.id ? a.setAttribute("aria-current", "true") : a.removeAttribute("aria-current"));
    qa(".lb-lista details").forEach(d => { if (d.dataset.cap === e.cap.nombre) d.open = true; });
    const actual = q('.lb-lista a[aria-current]'), lista = q(".lb-lista");
    if (actual && lista.clientHeight && (actual.offsetTop < lista.scrollTop || actual.offsetTop > lista.scrollTop + lista.clientHeight - 40))
      lista.scrollTop = actual.offsetTop - lista.clientHeight / 3;
    q(".lb-sel").value = e.id;
    if (conHash) try { history.replaceState(history.state, "", "#" + e.id); } catch (_) {}
    const carga = cache[e.archivo] || (cache[e.archivo] = fetch(new URL("../" + e.archivo, import.meta.url)).then(r => { if (!r.ok) throw new Error(r.status); return r.json(); }));
    carga.then(T => { if (E !== e) return; prepara(T); pinta(); })
      .catch(err => { q(".lb-narr").textContent = "No se ha podido cargar esta demostración (" + err.message + ")."; });
  }

  function prepara(T) {
    D = T; L = D.codigo.replace(/\n$/, "").split("\n"); P = D.pasos || []; M = D.mensajes || []; F = D.focos || [];
    modoMsg = P.length === 0 && M.length > 0;
    LM = [...new Set(M.map(m => m.linea))].sort((a, b) => a - b);
    N = modoMsg ? LM.length : P.length;
    const C = E.config;
    q(".lb-tit").textContent = C.titulo || "Paso a paso";
    q(".lb-etq").textContent = C.etiqueta || "Lean";
    q(".lb-etq").hidden = !C.etiqueta;
    q(".lb-idea").innerHTML = C.idea ? md(C.idea) : ""; q(".lb-idea").hidden = !C.idea;
    q(".lb-real").href = EDITOR + encodeURIComponent((I.editor && I.editor.proyecto) || "mathlib-stable") + "&code=" + encodeURIComponent(D.codigo);
    q(".lb-prueba p").textContent = C.espera_error
      ? "Este programa tiene un error a propósito. Ábrelo en el editor oficial de Lean, en el navegador, y arréglalo."
      : modoMsg ? "¿Y si cambias una orden? Abre este mismo programa en el editor oficial de Lean, en el navegador, y prueba las tuyas."
      : "¿Y si cambias una táctica? Abre esta misma demostración en el editor oficial de Lean, en el navegador, y escribe la tuya.";
    const libro = q(".lb-libro");
    libro.href = enlace(E.cap.url) + (E.ancla ? "#" + E.ancla : "");
    libro.textContent = "En el libro: " + E.cap.titulo + (E.apartado ? " · " + E.apartado.replace(/^\d+\s*·\s*/, "") : "") + " →";
    q(".lb-cons-bloque").hidden = !M.length;
    q(".lb-pred").closest("label").hidden = modoMsg;
    q(".lb-sw").hidden = modoMsg;
    q(".lb-rango").max = N;
  }

  // ── piezas de la narración (las mismas reglas que metas.mjs) ──
  function esCadena(p) {
    if (p.despues.length) return false;
    if (nombreTactica(p.tactica) === "calc") return true;
    const l = p.tactica.split("\n");
    return l.length > 1 && /\bwith\s*$/.test(l[0]) && /^\s*\|/.test(l[1] || "");
  }
  function errorEnDecl(p) {
    let ini = p.linea;
    while (ini > 1 && !/^(example|theorem|lemma|def)\b/.test(L[ini - 1] || "")) ini--;
    return M.some(m => m.grave === "error" && m.linea >= ini && m.linea <= p.lineaFin);
  }
  function pendientes(p) {
    const fs = F.filter(f => f.lineaFin === p.lineaFin && f.colFin === p.colFin).sort((a, b) => (a.linea - b.linea) || (a.col - b.col));
    return fs.length ? fs[0].despues : [];
  }
  function narracion() {
    const notas = E.config.notas || {};
    if (modoMsg) {
      if (k === 0) return "Cada línea es una orden para Lean. Pulsa <b>Paso ▶</b> y mira qué contesta Lean a cada una en <b>Mensajes de Lean</b>.";
      const n = LM[k - 1], lin = L[n - 1].trim(), orden = /^#print\s+axioms\b/.test(lin) ? "#print axioms" : (lin.match(/^#?\w+/) || [""])[0];
      const ms = M.filter(m => m.linea === n);
      return (ORDENES[orden] || "") + " Lean contesta " + ms.map(m => (m.grave === "error" ? "con un error: " : m.grave === "aviso" ? "con un aviso: " : "") + "<code>" + esc(resumen(m.texto)) + "</code>").join(" y ") + "." + (notas[k] ? " " + md(notas[k]) : "");
    }
    if (N === 0) return "Esta demostración no tiene tácticas.";
    if (k === 0) {
      const g = P[0].antes.length;
      return "Al empezar, Lean pone en el panel lo que hay que demostrar: " + (g === 1 ? "una meta" : g + " metas") +
        ". Encima de la raya, lo que tienes (las hipótesis); en la línea de <code>⊢</code>, lo que te piden. Pulsa <b>Paso ▶</b>." + (notas[0] ? " " + md(notas[0]) : "");
    }
    const p = P[k - 1], nom = nombreTactica(p.tactica), base = nom.replace(/[!?]$/, "");
    if (oculto) return "Siguiente táctica: <code>" + esc(p.tactica.split("\n")[0]) + "</code>. ¿Qué cambiará en el panel? Piénsalo y pulsa <b>Paso ▶</b>.";
    const mProp = nom && D.codigo.match(new RegExp('^(?:open .* in\\s*)?(macro|elab|syntax)\\s+"' + nom.replace(/[?!]/g, "\\$&") + '[ "]', "m"));
    const propia = mProp ? (mProp[1] === "elab" ? "es una táctica definida en este mismo programa, más arriba, con <code>elab</code>: Lean ejecuta el programa de su definición." : "es una táctica definida en este mismo programa, más arriba: Lean la sustituye por lo que dice su definición.") : "";
    let t = "<code>" + esc(p.tactica.split("\n")[0]) + (p.tactica.includes("\n") ? " …" : "") + "</code> " + (propia || TACTICAS[nom] || TACTICAS[base] || "es una táctica: cambia las metas.");
    if (nom.endsWith("?") && !TACTICAS[nom] && TACTICAS[base]) t += " Con <code>?</code> al final, además, escribe en <b>Mensajes de Lean</b> cómo lo ha hecho.";
    if (/\sat\s+\S/.test(p.tactica.split("\n")[0])) t += " Con <code>at</code>, lo hace en una hipótesis en lugar de en la meta.";
    if (p.tactica.includes("<;>")) t += " Con <code>&lt;;&gt;</code>, la táctica de la derecha se aplica a todas las metas que deja la de la izquierda.";
    const a = p.antes.length, d = p.despues.length;
    if (esCadena(p)) return t + (nom === "calc" ? " Lean comprobará cada eslabón por separado." : " Cada rama, la que empieza por <code>|</code>, trabaja un caso.") + (notas[k] ? " " + md(notas[k]) : "");
    const err = M.find(m => m.grave === "error" && m.linea >= p.linea && m.linea <= p.lineaFin);
    if (err) return t + " Pero aquí no funciona: <b>Lean marca un error</b> en esta línea y la meta sigue abierta." + (notas[k] ? " " + md(notas[k]) : "");
    if (nom === "sorry") return t + " La meta desaparece del panel, pero <b>no está demostrada</b>." + (notas[k] ? " " + md(notas[k]) : "");
    const resto = d === 0 ? pendientes(p) : [];
    if (d === 0 && resto.length) t += " Esta meta queda <b>demostrada</b>. " + (resto.length === 1 ? "Sigue abierta una meta." : "Siguen abiertas " + resto.length + " metas.");
    else if (d === 0 && k === N && errorEnDecl(p)) t += " Esta meta queda <b>demostrada</b>, pero la prueba <b>no está completa</b>: Lean ha marcado un error más arriba.";
    else if (d === 0) t += k === N ? " <b>No queda ninguna meta: la demostración está completa.</b>" : " Esta meta queda <b>demostrada</b>.";
    else if (d > a) t += " Ahora hay " + plural(d, "meta", "metas") + " donde " + (a === 1 ? "había una" : "había " + a) + ".";
    else if (d < a) t += " Quedan " + plural(d, "meta", "metas") + ".";
    if (notas[k]) t += " " + md(notas[k]);
    return t;
  }

  // ── qué cambia en un paso: fichas y tarjetas marcadas ──
  function cambios(p) {
    if (esCadena(p)) return [{ k: "parte", t: nombreTactica(p.tactica) === "calc" ? "por eslabones" : "por casos" }];
    if (!p.despues.length) return nombreTactica(p.tactica) === "sorry" ? [{ k: "menos", t: "tapada con sorry" }] : [{ k: "cierra", t: "✓ meta cerrada" }];
    const c = [], a = parteMeta(p.antes[0]), d = parteMeta(p.despues[0]);
    if (p.despues.length > p.antes.length) c.push({ k: "parte", t: "se parte en " + (p.despues.length - p.antes.length + 1) + " metas" });
    const ta = tipos(a), td = tipos(d);
    for (const n in td) if (!(n in ta)) c.push({ k: "mas", t: "+ " + n + " : " + td[n] }); else if (ta[n] !== td[n]) c.push({ k: "cam", t: n + " cambia" });
    for (const n in ta) if (!(n in td)) c.push({ k: "menos", t: "− " + n });
    if (a.obj !== d.obj) c.push({ k: "cam", t: "la meta cambia" });
    if (!c.length) c.push({ k: "menos", t: "sin cambios a la vista" });
    return c;
  }
  const fichas = p => '<div class="lb-resumen">' + cambios(p).map(c => '<span class="lb-ficha ' + c.k + '">' + esc(c.t) + "</span>").join("") + "</div>";
  function tarjeta(texto, ref) {
    const m = parteMeta(texto), r = ref ? parteMeta(ref) : null, tr = r ? tipos(r) : {};
    let h = "";
    for (const x of m.hip) {
      if (!r) h += '<div class="hip">' + esc(x.texto) + "</div>";
      else if (!(x.nombres in tr)) h += '<div class="hip nueva">' + esc(x.texto) + '<span class="lb-m mas">nueva</span></div>';
      else if (tr[x.nombres] !== x.tipo) {
        const d = difiere(tr[x.nombres], x.tipo);
        h += '<div class="hip cambia">' + esc(x.nombres) + " : " + pintaDif(d, "+") + '<span class="lb-m cam">cambia</span><span class="viejo">antes: ' + esc(x.nombres) + " : " + pintaDif(d, "-") + "</span></div>";
      } else h += '<div class="hip">' + esc(x.texto) + "</div>";
    }
    if (r) { const hay = new Set(m.hip.map(x => x.nombres)); for (const x of r.hip) if (!hay.has(x.nombres)) h += '<div class="hip sale">' + esc(x.texto) + '<span class="lb-m menos">se va</span></div>'; }
    let o;
    if (r && r.obj !== m.obj) { const d = difiere(r.obj, m.obj); o = '<div class="obj cambia' + (m.hip.length ? "" : " solo") + '"><span class="viejo">antes: ' + pintaDif(d, "-") + "</span>" + pintaDif(d, "+") + "</div>"; }
    else o = '<div class="obj' + (m.hip.length ? "" : " solo") + '">' + esc(m.obj) + "</div>";
    return '<div class="lb-meta">' + (m.caso ? '<div class="caso">caso ' + esc(m.caso) + "</div>" : "") + h + o + "</div>";
  }
  // El panel después del paso k (o al empezar), con los cambios marcados
  function estado() {
    if (k === 0) return '<p class="lb-micro">Lo que hay que demostrar</p>' + (N ? P[0].antes.map(g => tarjeta(g)).join("") : "");
    const p = P[k - 1], nom = nombreTactica(p.tactica);
    if (oculto) return '<p class="lb-micro">Antes de ' + esc(nom) + "</p>" + p.antes.map(g => tarjeta(g)).join("") + '<div class="lb-tapado">¿Qué cambiará con <code>' + esc(p.tactica.split("\n")[0]) + "</code>? Piénsalo y pulsa Paso ▶</div>";
    let h = '<p class="lb-micro">Después de ' + esc(nom) + "</p>" + fichas(p);
    if (p.despues.length) h += p.despues.map((g, i) => tarjeta(g, i === 0 || p.despues.length > p.antes.length ? p.antes[0] : null)).join("");
    else if (nom === "sorry") h += '<div class="lb-sorry">⚠ Meta tapada con sorry: sin demostrar.</div>';
    else if (esCadena(p)) h += '<div class="lb-cadena">' + (nom === "calc" ? "La meta se demuestra eslabón a eslabón." : "La meta se reparte en casos, uno por rama.") + " Pulsa <b>Paso ▶</b> para comprobarlos.</div>";
    else {
      h += '<div class="lb-hecho">' + (k === N && !errorEnDecl(p) ? "✓ No quedan metas: demostrado." : "✓ Meta cerrada.") + "</div>";
      const r = pendientes(p);
      if (r.length) h += '<p class="lb-micro" style="margin-top:6px !important">' + (r.length === 1 ? "Sigue abierta" : "Siguen abiertas") + "</p>" + r.map(g => tarjeta(g)).join("");
    }
    if (p.antes.length > 1 && p.despues.length && p.despues.length <= p.antes.length) h += '<p class="lb-micro" style="margin-top:6px !important">y ' + plural(p.antes.length - 1, "meta más", "metas más") + " en espera</p>";
    return h;
  }
  const metasTras = i => { if (i === 0) return P[0] ? P[0].antes.length : 0; const p = P[i - 1]; return p.despues.length || pendientes(p).length; };

  function pintaCodigo() {
    const p = k === 0 ? null : modoMsg ? { linea: LM[k - 1], lineaFin: LM[k - 1], col: 0, colFin: L[LM[k - 1] - 1].length } : P[k - 1];
    // En pantallas estrechas, solo la declaración que se está viendo (el código y el panel caben juntos)
    let ini = 1, fin = L.length;
    if (estrecho() && !modoMsg && P.length) {
      const ref = p ? p.linea : P[0].linea;
      ini = ref; while (ini > 1 && !/^(example|theorem|lemma|def)\b/.test(L[ini - 1])) ini--;
      fin = p ? p.lineaFin : ref; while (fin < L.length && L[fin] && L[fin].trim() !== "" && !/^(example|theorem|lemma|def)\b/.test(L[fin])) fin++;
    }
    q(".lb-codigo").innerHTML = L.map((l, i) => {
      const n = i + 1;
      if (n < ini || n > fin) return "";
      let html = colorea(l), clase = "ln";
      if (p && n >= p.linea && n <= p.lineaFin) {
        clase += " activa";
        if (p.linea === p.lineaFin) html = colorea(l.slice(0, p.col)) + '<span class="tac">' + colorea(l.slice(p.col, p.colFin)) + "</span>" + colorea(l.slice(p.colFin));
      } else if (p && n < p.linea) clase += " hecha";
      return '<span class="' + clase + '"><span class="no">' + n + '</span><span class="tx">' + (html || " ") + "</span></span>";
    }).join("");
    q(".lb-donde").textContent = p ? "línea " + p.linea : "al empezar";
    // Si la táctica queda fuera por la derecha (líneas largas, móvil), el código se desplaza hasta ella
    const pre = q(".lb-codigo"), tac = pre.querySelector(".tac");
    if (tac && (tac.offsetLeft + tac.offsetWidth > pre.scrollLeft + pre.clientWidth || tac.offsetLeft < pre.scrollLeft))
      pre.scrollLeft = Math.max(0, tac.offsetLeft - 48);
    else if (!tac) pre.scrollLeft = 0;
  }
  function pintaCinta() {
    const c = q(".lb-cinta");
    c.hidden = modoMsg || vista !== "panel";
    if (c.hidden) return;
    c.innerHTML = '<button type="button" class="lb-chip ' + (k === 0 ? "actual" : "hecha") + '" data-k="0">inicio</button>' +
      P.map((p, i) => '<button type="button" class="lb-chip ' + (i + 1 === k ? "actual" : i + 1 < k ? "hecha" : "") + '" data-k="' + (i + 1) + '" title="' + esc(p.tactica) + '">' + esc(p.tactica.split("\n")[0]) + "</button>").join("");
  }
  function pintaPelicula() {
    let h = "";
    for (let i = 0; i <= N; i++) {
      let mini, fin = false;
      if (i > 0) {
        const p = P[i - 1], c = cambios(p)[0], et = { mas: "+ hip.", menos: "− hip.", cam: "cambia", cierra: "cierra", parte: "parte" }[c.k];
        h += '<div class="lb-junta' + (i <= k ? " hecha" : "") + '" aria-hidden="true"><span class="t">' + esc(nombreTactica(p.tactica) || p.tactica) + '</span><span class="lin"></span><span>' + et + "</span></div>";
      }
      const p = i ? P[i - 1] : null;
      const txt = !p ? P[0].antes[0] : p.despues.length ? p.despues[0] : (pendientes(p)[0] || null);
      if (txt === null) { fin = true; mini = esCadena(p) ? "por partes…" : i === N ? "✓ demostrado" : "✓ cerrada"; }
      else { const m = parteMeta(txt); mini = m.hip.slice(-2).map(x => esc(x.texto)).join("\n") + (m.hip.length ? "\n" : "") + '<span class="o">' + esc(m.obj) + "</span>"; }
      h += '<button type="button" class="lb-foto' + (i === k ? " actual" : "") + (fin ? " fin" : "") + '" data-k="' + i + '" aria-label="' + (i ? "Después del paso " + i : "Al empezar") + '"><div class="num">' + (i ? "tras " + i : "inicio") + '</div><div class="mini">' + (fin ? esc(mini) : mini) + "</div></button>";
    }
    const tira = q(".lb-tira");
    tira.innerHTML = h;
    q(".lb-rango").value = k;
    q(".lb-foto-tit").textContent = k ? "Fotograma " + k + " · tras " + nombreTactica(P[k - 1].tactica) : "Fotograma 0 · al empezar";
    q(".lb-num2").textContent = oculto ? "?" : plural(metasTras(k), "meta", "metas");
    q(".lb-grande").innerHTML = estado();
    const f = tira.querySelector(".lb-foto.actual");
    if (f) tira.scrollTo({ left: f.offsetLeft - (tira.clientWidth - f.clientWidth) / 2, behavior: "auto" });
  }
  function pintaMensajes() {
    if (!M.length) return;
    const hasta = k === 0 ? 0 : modoMsg ? LM[k - 1] : (k === N ? Infinity : P[k - 1].lineaFin);
    const vis = M.filter(m => m.linea <= hasta);
    q(".lb-consola").innerHTML = vis.length ? vis.map(m => '<div class="' + m.grave + (modoMsg && m.linea === hasta ? " actual" : "") + '"><span class="lin">línea ' + m.linea + " · </span>" + esc(m.texto) + "</div>").join("") : '<span class="lin">(todavía nada)</span>';
  }
  function pinta() {
    if (!D) return;
    pintaCodigo(); pintaCinta();
    const peli = vista === "pelicula" && !modoMsg;
    q(".lb-vpanel").hidden = peli || modoMsg;
    q(".lb-vpeli").hidden = !peli;
    qa(".lb-sw button").forEach(b => b.setAttribute("aria-pressed", b.dataset.v === vista));
    if (peli) pintaPelicula();
    else if (!modoMsg) { q(".lb-panel").innerHTML = estado(); q(".lb-num").textContent = oculto ? "?" : N ? plural(metasTras(k), "meta", "metas") : ""; }
    q(".lb-narr").innerHTML = narracion();
    pintaMensajes();
    q(".lb-cuenta").textContent = N ? "Paso " + k + " de " + N : "";
    q(".lb-atras").disabled = k === 0;
    q(".lb-sigue").disabled = k === N && !oculto;
  }

  function avanza() {
    if (oculto) { oculto = false; pinta(); return; }
    if (k >= N) { para(); return; }
    k++; oculto = pred() && !modoMsg; pinta();
  }
  function ve(n) { para(); oculto = false; k = Math.max(0, Math.min(N, n)); pinta(); }
  function para() { if (timer) { clearInterval(timer); timer = null; q(".lb-play").textContent = "Reproducir"; } }
  function cambiaVista(v) { vista = v; try { localStorage.setItem(CLAVE_VISTA, v); } catch (e) {} pinta(); }

  q(".lb-sigue").addEventListener("click", () => { para(); avanza(); });
  q(".lb-atras").addEventListener("click", () => ve(k - 1));
  q(".lb-reinicia").addEventListener("click", () => ve(0));
  q(".lb-pred").addEventListener("change", () => { oculto = false; pinta(); });
  q(".lb-play").addEventListener("click", () => {
    if (timer) { para(); return; }
    if (k === N) { k = 0; oculto = false; }
    q(".lb-play").textContent = "Pausa";
    timer = setInterval(() => { avanza(); if (oculto || k === N) para(); }, 1400);
  });
  qa(".lb-sw button").forEach(b => b.addEventListener("click", () => cambiaVista(b.dataset.v)));
  el.querySelector(".lb-main").addEventListener("click", e => { const b = e.target.closest("[data-k]"); if (b) { ve(+b.dataset.k); const n = el.querySelector('[data-k="' + k + '"]'); if (n) n.focus(); } });
  q(".lb-rango").addEventListener("input", e => ve(+e.target.value));
  q(".lb-lista").addEventListener("click", e => { const a = e.target.closest("a[data-id]"); if (!a) return; e.preventDefault(); elige(a.dataset.id, true); });
  q(".lb-sel").addEventListener("change", e => elige(e.target.value, true));

  const raiz = q(".lb"), proy = q(".lb-proy");
  raiz.tabIndex = -1;
  const proyectando = () => ((raiz.getRootNode().fullscreenElement || document.fullscreenElement) === raiz);
  if (!document.fullscreenEnabled || !raiz.requestFullscreen) proy.remove();
  else proy.addEventListener("click", () => { if (proyectando()) document.exitFullscreen(); else raiz.requestFullscreen().then(() => raiz.focus()).catch(() => {}); });
  const alCambiarPantalla = () => { const on = proyectando(); proy.setAttribute("aria-pressed", on ? "true" : "false"); proy.textContent = on ? "Salir de la proyección" : "Proyectar"; pinta(); };
  document.addEventListener("fullscreenchange", alCambiarPantalla);
  // Teclado: dentro del laboratorio, o en la página si nada tiene el foco (es el único visualizador de la página)
  function teclas(e) {
    if (e.defaultPrevented || e.ctrlKey || e.metaKey || e.altKey) return;
    // anywidget pinta dentro de un shadow DOM: el objetivo real es el primero de composedPath()
    const camino = e.composedPath ? e.composedPath() : [e.target], t = camino[0];
    if (t !== document.body && t !== document.documentElement && !camino.includes(raiz)) return;
    if (t.matches && t.matches("input:not([type=range]):not([type=checkbox]), textarea, select")) return;
    if (t.matches && t.matches("input[type=range]") && (e.key === "ArrowRight" || e.key === "ArrowLeft")) return;
    const acciones = {
      ArrowRight: () => q(".lb-sigue").click(), PageDown: () => q(".lb-sigue").click(),
      ArrowLeft: () => q(".lb-atras").click(), PageUp: () => q(".lb-atras").click(),
      Home: () => q(".lb-reinicia").click(), End: () => ve(N), p: () => q(".lb-play").click(), P: () => q(".lb-play").click(),
      v: () => !modoMsg && cambiaVista(vista === "panel" ? "pelicula" : "panel"), V: () => !modoMsg && cambiaVista(vista === "panel" ? "pelicula" : "panel"),
      f: () => proy.isConnected && proy.click(), F: () => proy.isConnected && proy.click(),
    };
    if (acciones[e.key]) { e.preventDefault(); acciones[e.key](); }
  }
  document.addEventListener("keydown", teclas);
  // Si cambia el ancho (girar el móvil), el código pasa de entero a la declaración actual y al revés
  let antes = null;
  const ro = new ResizeObserver(() => { const ahora = estrecho(); if (ahora !== antes) { antes = ahora; pinta(); } });
  ro.observe(q(".lb-raiz"));
  const alHash = () => { const id = decodeURIComponent(location.hash.slice(1)); if (EJ.some(x => x.id === id) && (!E || E.id !== id)) elige(id, false); };
  window.addEventListener("hashchange", alHash);

  const inicial = decodeURIComponent(location.hash.slice(1));
  elige(EJ.some(x => x.id === inicial) ? inicial : EJ[0].id, false);
  return () => { para(); ro.disconnect(); document.removeEventListener("keydown", teclas); document.removeEventListener("fullscreenchange", alCambiarPantalla); window.removeEventListener("hashchange", alHash); };
}

export default { render };
