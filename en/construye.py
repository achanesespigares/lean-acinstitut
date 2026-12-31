"""construye.py · monta el libro en inglés en en/_obra y, con --web, lo construye con MyST en /en.

    python3 en/construye.py            capítulos, visualizadores, trazas e índice del laboratorio (sin web)
    python3 en/construye.py --web      además, la web en en/_obra/_build/html, lista para copiar a /en
    … --sin-red                        el índice del laboratorio, sin consultar la versión del editor de Lean

No hace falta Lean ni Mathlib: las trazas en inglés salen de las que grabó Lean con los programas en español (graba.py), así
que siempre van al día con ellas. Si un programa cambia en español y no en inglés, se para.
"""
import json, os, re, shutil, subprocess, sys
from pathlib import Path

EN = Path(__file__).resolve().parent
RAIZ, OBRA = EN.parent, EN / "_obra"
sys.path.insert(0, str(EN))
sys.dont_write_bytecode = True
import graba

# origen → tabla: hay dos laboratorio.mjs (el visualizador y el programa que escribe su índice)
CON_TABLA = {"widgets/metas.mjs": "metas.mjs", "widgets/rutas.mjs": "rutas.mjs", "widgets/laboratorio.mjs": "laboratorio.mjs",
             "herramientas/laboratorio.mjs": "herramientas-laboratorio.mjs"}
TITULO_A_FONDO = 'content:"A fondo"', 'content:"In depth"'


def corre(*a, **k):
    subprocess.run([str(x) for x in a], check=True, **k)


shutil.rmtree(OBRA, ignore_errors=True)
OBRA.mkdir()
shutil.copytree(EN / "chapters", OBRA / "chapters")
for f in ("index.md", "myst.yml"):
    shutil.copy(EN / f, OBRA / f)

shutil.copytree(RAIZ / "estilo", OBRA / "estilo")
css = OBRA / "estilo" / "ac-institut.css"
texto = css.read_text(encoding="utf-8")
if texto.count(TITULO_A_FONDO[0]) != 1:
    raise SystemExit("estilo/ac-institut.css: ya no está la cápsula «A fondo»")
css.write_text(texto.replace(*TITULO_A_FONDO) + (EN / "estilo-en.css").read_text(encoding="utf-8"), encoding="utf-8")
(OBRA / "node_modules").symlink_to(RAIZ / "node_modules")
shutil.copy(RAIZ / "package.json", OBRA)

corre(sys.executable, EN / "traduce.py", *[x for f, t in CON_TABLA.items() for x in (RAIZ / f, EN / "textos" / f"{t}.txt", OBRA / f)])
graba.genera(OBRA / "datos")

# el índice del laboratorio, con el programa del libro: lee los capítulos y las frases de las tácticas en inglés
(OBRA / "herramientas" / "lean").mkdir()
for f in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(RAIZ / "herramientas" / "lean" / f, OBRA / "herramientas" / "lean" / f)
corre("node", OBRA / "herramientas" / "laboratorio.mjs", *(["--sin-red"] if "--sin-red" in sys.argv else []))

if "--web" in sys.argv:
    corre(RAIZ / "node_modules" / ".bin" / "myst", "build", "--html", cwd=OBRA, env={**os.environ, "BASE_URL": "/en"})
    web = OBRA / "_build" / "html"
    shutil.copytree(OBRA / "datos", web / "datos")
    # lo que piden los capítulos y el laboratorio (trazas, páginas y apartados) tiene que estar en la web
    rotos = []
    for c in (EN / "chapters").glob("*.md"):
        t = c.read_text(encoding="utf-8")
        rotos += [f"{c.name}: {a}" for a in re.findall(r'"archivo":"([^"]+)"', t) if not (web / a).exists()]
    for c in json.loads((web / "datos" / "laboratorio.json").read_text(encoding="utf-8"))["capitulos"]:
        pagina = (web / c["url"] / "index.html")
        html = pagina.read_text(encoding="utf-8") if pagina.exists() else ""
        rotos += [f"laboratorio: {e['id']} lleva a {c['url']}#{e['ancla']}" for e in c["ejemplos"] if e["ancla"] and f'id="{e["ancla"]}"' not in html]
    if rotos:
        raise SystemExit("no está en la web: " + ", ".join(sorted(rotos)))
