#!/usr/bin/env node
// laboratorio.mjs · escribe datos/laboratorio.json, el índice del laboratorio de Lean (AC Institut).
//
// El laboratorio no graba nada propio: reúne los visualizadores de metas de los capítulos.
// Este programa lee cada capítulo de la lista, encuentra sus directivas {anywidget} ../widgets/metas.mjs
// (título, etiqueta, idea, notas y archivo de la traza), el apartado en el que está cada una y si va
// dentro de un bloque «A fondo». Las frases que explican cada táctica salen de widgets/metas.mjs.
// Así, si un ejemplo cambia en el libro, cambia en el laboratorio al volver a construir.
//
// También mira qué versión de Lean usa el editor oficial (live.lean-lang.org, proyecto mathlib-stable)
// y avisa si no es la del libro (herramientas/lean/lean-toolchain).
//
// Uso:  node herramientas/laboratorio.mjs            (los capítulos de LISTA)
//       node herramientas/laboratorio.mjs --sin-red  (sin consultar el editor)
import { readFileSync, writeFileSync, existsSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
import { TACTICAS, ORDENES } from "../widgets/metas.mjs";

const RAIZ = join(dirname(fileURLToPath(import.meta.url)), "..");
// Los capítulos que entran en el laboratorio: todo el libro (partes I a V y los dos proyectos).
const LISTA = [
  "01-calculadora", "02-funciones", "03-proposiciones", "04-panel", "05-reescribir",
  "06-implicacion", "07-disyuncion", "08-negacion", "09-cuantificadores", "10-calc",
  "11-induccion", "12-divisibilidad", "13-desigualdades", "14-ring", "15-congruencias",
  "16-conjuntos", "17-inyectivas", "18-sucesiones", "19-continuidad", "20-buscar",
  "21-prop-tipos", "22-universos", "23-automaticas", "24-nucleo", "25-tacticas",
  "26-fabricante", "27-rsa",
];
const PROYECTO_EDITOR = "mathlib-stable";

// El identificador que MyST da a un título (comprobado con los .json de la web construida):
// minúsculas, todo lo que no sea a-z o 0-9 pasa a «-», y si empieza por cifra lleva «id-» delante.
export function ancla(titulo) {
  const s = titulo.toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "");
  return /^\d/.test(s) ? "id-" + s : s;
}
// La dirección de un capítulo en la web: capitulos/06-implicacion.md → capitulos/implicacion
const slug = nombre => nombre.replace(/^\d+-/, "");

function leeCapitulo(nombre) {
  const texto = readFileSync(join(RAIZ, "capitulos", nombre + ".md"), "utf8");
  const titulo = (texto.match(/^title:\s*(.*)$/m) || [, nombre])[1].trim().replace(/^["']|["']$/g, "");
  const lineas = texto.split("\n");
  const ejemplos = [];
  let apartado = null, pila = [], n = 0;
  for (let i = 0; i < lineas.length; i++) {
    const l = lineas[i];
    const h = l.match(/^#{2,3}\s+(.*)$/);
    if (h) apartado = h[1].trim();
    // bloques {div}: «:::{div}» o «::::{div}», con «:class: afondo» en la línea siguiente
    const abre = l.match(/^(:{3,})\{div\}/);
    if (abre) { pila.push({ marca: abre[1], afondo: /:class:.*\bafondo\b/.test(lineas[i + 1] || "") }); continue; }
    if (pila.length && l.trim() === pila[pila.length - 1].marca) { pila.pop(); continue; }
    if (l.startsWith("```{anywidget} ../widgets/metas.mjs")) {
      const cuerpo = JSON.parse(lineas[i + 1]);
      n++;
      if (!cuerpo.archivo) throw new Error(`${nombre}: el visualizador ${n} no tiene traza (ejecuta npm run trazas)`);
      if (!existsSync(join(RAIZ, cuerpo.archivo))) throw new Error(`${nombre}: falta ${cuerpo.archivo}`);
      ejemplos.push({
        id: slug(nombre) + "-" + n,
        archivo: cuerpo.archivo,
        config: cuerpo.config || {},
        apartado, ancla: apartado ? ancla(apartado) : null,
        afondo: pila.some(b => b.afondo),
      });
    }
  }
  return { nombre, slug: slug(nombre), titulo, url: "capitulos/" + slug(nombre), ejemplos };
}

// Lean y Mathlib del editor oficial, leídos de su propio servidor (las mismas rutas que usa el editor)
async function versionEditor() {
  if (process.argv.includes("--sin-red")) return null;
  try {
    const pide = ruta => fetch(`https://live.lean-lang.org/api/${ruta}/${PROYECTO_EDITOR}`, { signal: AbortSignal.timeout(20000) });
    const [t, m] = await Promise.all([pide("toolchain"), pide("manifest")]);
    if (!t.ok || !m.ok) return null;
    const mathlib = (await m.json()).packages.find(p => p.name === "mathlib");
    return (await t.text()).trim() + " · mathlib " + (mathlib ? mathlib.rev.slice(0, 7) : "?");
  } catch { return null; }
}
const mathlibLibro = JSON.parse(readFileSync(join(RAIZ, "herramientas", "lean", "lake-manifest.json"), "utf8"))
  .packages.find(p => p.name === "mathlib").rev.slice(0, 7);

// La parte de cada capítulo, del índice del libro (myst.yml): «- title: Parte …» y sus «children»
function partes() {
  const r = {}; let actual = null;
  for (const l of readFileSync(join(RAIZ, "myst.yml"), "utf8").split("\n")) {
    const t = l.match(/^\s*- title:\s*(.*)$/); if (t) { actual = t[1].trim(); continue; }
    const f = l.match(/^\s*- file:\s*capitulos\/(.*)\.md\s*$/); if (f && /^\s{8,}-/.test(l)) r[f[1]] = actual;
  }
  return r;
}
const PARTE = partes();
const capitulos = LISTA.map(leeCapitulo).map(c => ({ ...c, parte: PARTE[c.nombre] || null, numero: +(c.nombre.match(/^(\d+)/) || [, 0])[1] }));
const libro = readFileSync(join(RAIZ, "herramientas", "lean", "lean-toolchain"), "utf8").trim() + " · mathlib " + mathlibLibro;
const editor = await versionEditor();
const indice = {
  editor: { proyecto: PROYECTO_EDITOR, lean: editor, libro, coincide: editor === null ? null : editor === libro },
  tacticas: TACTICAS, ordenes: ORDENES, capitulos,
};
writeFileSync(join(RAIZ, "datos", "laboratorio.json"), JSON.stringify(indice, null, 1) + "\n");
const total = capitulos.reduce((s, c) => s + c.ejemplos.length, 0);
console.log(`datos/laboratorio.json: ${capitulos.length} capítulo(s), ${total} ejemplo(s).`);
if (editor === null) console.log("No he podido consultar la versión del editor oficial.");
else if (editor !== libro) console.log(`::warning::El editor oficial (${PROYECTO_EDITOR}) usa ${editor} y el libro ${libro}: los ejemplos podrían comportarse distinto en «Ahora inténtalo tú».`);
else console.log(`El editor oficial (${PROYECTO_EDITOR}) usa la misma versión que el libro: ${libro}.`);
