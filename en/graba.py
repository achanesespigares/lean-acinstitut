"""graba.py · las trazas de Lean en inglés, sacadas de las que grabó Lean con los programas en español.

    python3 en/graba.py             comprueba los programas y dice cuántas trazas salen (no escribe nada)
    python3 en/graba.py CARPETA     además, escribe CARPETA/trazas/<capítulo>-<n>.json

Para volver a grabar con Lean hace falta Mathlib (unos 7 GB). Mientras no se haga, ningún resultado se escribe a mano:
1. Cada programa en inglés tiene que ser el español pieza a pieza: solo cambian los nombres propios, los comentarios y
   los textos entre comillas (y los números de CIFRAS). El cambio de nombres tiene que ser uno a uno en cada programa (a un nombre español le toca
   siempre el mismo inglés, dos no acaban en uno, y ninguno coincide con otro que ya estuviera), así que para Lean son el
   mismo programa: los nombres no cambian lo que se demuestra.
2. A la grabación española se le cambian esos nombres y textos, y las columnas se vuelven a contar en el programa inglés.
   El texto de cada táctica no se traduce: se lee del programa inglés, en su sitio.
3. Se comprueba que, deshaciendo el cambio, sale la grabación española entera, sin una diferencia.
Si algo no cuadra, se para. Con Mathlib instalada, «npm run trazas» sobre los capítulos ingleses tiene que dar lo mismo.
"""
import json, re, sys
from pathlib import Path

EN = Path(__file__).resolve().parent
RAIZ = EN.parent
BLOQUE = re.compile(r"```lean\n(.*?)```", re.S)
VISOR = re.compile(r"```\{anywidget\} \.\./widgets/metas\.mjs\n(.*?)\n```", re.S)
PIEZA = re.compile(r"""(?P<com>--[^\n]*|/-.*?-/)|(?P<txt>"(?:[^"\\]|\\.)*")|(?P<nom>[^\W\d][\w'₀-₉!?]*)|(?P<num>\d+)|(?P<esp>\s+)|(?P<otro>.)""", re.S)
# Lean parte los renglones largos de una meta al llegar a 120 columnas y los de un mensaje, a 120: con nombres de otra longitud,
# el corte podría caer en otro sitio. Se avisa si una línea con nombres cambiados pasa de aquí.
ANCHO = 100
# Los únicos números que cambian: el SOS del libro de Sage en inglés (sin Ñ, S = 29 y O = 25) y su cifrado con la misma llave.
# Lean 4.36.0, sin Mathlib, acepta la cuenta nueva con decide +kernel: en/comprobaciones/lean.py la repite.
CIFRAS = {"27-rsa-7": {"302630": "292529", "705788091757": "250391786898"}}


def parejas():
    p = dict(l.split("|") for l in (EN / "parejas.txt").read_text(encoding="utf-8").split() if "|" in l)
    es = {q.name: q for q in (RAIZ / "capitulos").glob("*.md")}
    for c in sorted((EN / "chapters").glob("*.md")):
        n = re.match(r"\d+", c.name)
        q = es.get(p.get(c.name, "")) or next((x for k, x in es.items() if n and k.startswith(n.group() + "-")), None)
        if not q:
            raise SystemExit(f"{c.name}: no sé cuál es su capítulo en español")
        yield q, c


def visores(ruta):
    """(programa, cuerpo) de cada visualizador, como los empareja herramientas/trazar.py."""
    t = ruta.read_text(encoding="utf-8")
    for w in VISOR.finditer(t):
        previos = list(BLOQUE.finditer(t, 0, w.start()))
        if not previos:
            raise SystemExit(f"{ruta.name}: visualizador sin bloque ```lean encima")
        yield previos[-1][1], json.loads(w[1])


def piezas(s):
    return [(m.lastgroup, m.group(), m.start(), m.end()) for m in PIEZA.finditer(s)]


def cambio(es, en, donde):
    """El cambio de nombres y de textos entre un programa y su traducción. Se para si no son el mismo programa."""
    a, b = ([p for p in piezas(s) if p[0] != "esp"] for s in (es, en))
    if len(a) != len(b):
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x[0] != y[0] or x[0] == "otro" and x[1] != y[1]), min(len(a), len(b)))
        raise SystemExit(f"{donde}: no son las mismas piezas; la primera distinta: {a[i:i+3]} / {b[i:i+3]}")
    cifras = CIFRAS.get(donde, {})
    nombres, textos = {}, {}
    for x, y in zip(a, b):
        if x[0] != y[0] or x[0] in ("num", "otro") and cifras.get(x[1], x[1]) != y[1]:
            raise SystemExit(f"{donde}: «{x[1]}» en español, «{y[1]}» en inglés")
        if es.count("\n", 0, x[2]) != en.count("\n", 0, y[2]):
            raise SystemExit(f"{donde}: «{y[1]}» está en otra línea que en español")
        d = nombres if x[0] == "nom" else textos if x[0] == "txt" else None
        if d is not None and d.setdefault(x[1], y[1]) != y[1]:
            raise SystemExit(f"{donde}: «{x[1]}» se traduce de dos maneras: «{d[x[1]]}» y «{y[1]}»")
    if len(set(nombres.values())) != len(nombres):
        raise SystemExit(f"{donde}: dos nombres distintos acaban siendo el mismo")
    if [l for l in es.split("\n") if not l.strip()] and [bool(l.strip()) for l in es.split("\n")] != [bool(l.strip()) for l in en.split("\n")]:
        raise SystemExit(f"{donde}: las líneas en blanco no están en el mismo sitio")
    return {k: v for k, v in nombres.items() if k != v} | cifras, {k: v for k, v in textos.items() if k != v}


def columnas(es, en):
    """Función que lleva una posición (línea, columna) del programa español a la del inglés: los bordes de cada pieza."""
    a, b = ([p for p in piezas(s) if p[0] != "esp"] for s in (es, en))

    def sitio(s):
        ini = [0] + [m.end() for m in re.finditer("\n", s)]
        return lambda i: (lambda n: (n + 1, i - ini[n]))(s.count("\n", 0, i))
    pa, pb, mapa = sitio(es), sitio(en), {}
    for x, y in zip(a, b):
        mapa[pa(x[2])], mapa[pa(x[3])] = pb(y[2]), pb(y[3])
    # si dos piezas se tocan, el final de una y el principio de la otra son el mismo sitio en los dos programas
    return mapa


def textos_de_programa(textos):
    """Los trozos de los textos entre comillas que pueden salir en un mensaje: lo que queda fuera de {…}."""
    r = {}
    for k, v in textos.items():
        a, b = (re.split(r"\{[^}]*\}", x[1:-1]) for x in (k, v))
        if len(a) != len(b):
            raise SystemExit(f"el texto {k} no tiene los mismos huecos que {v}")
        r |= {x.strip(): y.strip() for x, y in zip(a, b) if x.strip() and x != y}
    return r


def traduce(s, nombres, trozos, avisa=None):
    for k, v in sorted(trozos.items(), key=lambda p: -len(p[0])):
        s = s.replace(k, v)
    # en los mensajes, Lean escribe los nombres entre comillas simples ('usa'), y la de cierre no es parte del nombre
    s = re.sub(r"'([^\W\d][\w₀-₉!?]*)'", lambda m: "'" + nombres.get(m[1], m[1]) + "'", s)
    r = "".join(nombres.get(t, t) if g in ("nom", "num") else renombra(t, nombres) if g in ("com", "txt") else t for g, t, *_ in piezas(s))
    if avisa and r != s:
        for l in r.split("\n"):
            if len(l) > ANCHO or re.match(r"\s", l):
                avisa(l)
    return r


def renombra(t, nombres):
    return re.sub(r"[^\W\d][\w'₀-₉!?]*", lambda m: nombres.get(m[0], m[0]), t)


def tipo(t, nombres):
    """La clase de una táctica definida en el propio programa lleva su nombre: macro "lineal" → tacticLineal, y con argumentos, tacticLineal_."""
    may = lambda s: s[0].upper() + s[1:]
    for k, v in nombres.items():
        if t.rstrip("_") == "tactic" + may(k):
            return "tactic" + may(v) + t[len("tactic") + len(k):]
    return t


def sustituye(D, es, en, mapa, nombres, trozos, donde, avisa=None):
    def col(l, c):
        if (l, c) not in mapa:
            raise SystemExit(f"{donde}: la grabación señala la línea {l}, columna {c}, que no es el borde de ninguna pieza")
        return mapa[l, c][1]
    lineas, nuevas = es.split("\n"), en.split("\n")

    def trozo(ls, p, a, b):
        t = ls[p["linea"] - 1:p["lineaFin"]]
        t[-1] = t[-1][:b]
        t[0] = t[0][a:]
        return "\n".join(t)
    R = {**D, "codigo": en, "pasos": [], "focos": [], "mensajes": []}
    for p in D["pasos"]:
        q = {**p, "col": col(p["linea"], p["col"]), "colFin": col(p["lineaFin"], p["colFin"])}
        if trozo(lineas, p, p["col"], p["colFin"]) != p["tactica"]:
            raise SystemExit(f"{donde}: la táctica «{p['tactica']}» no está donde dice la grabación")
        q["tactica"] = trozo(nuevas, q, q["col"], q["colFin"])
        q["antes"], q["despues"] = ([traduce(g, nombres, trozos, avisa) for g in p[k]] for k in ("antes", "despues"))
        q["tipo"] = tipo(p["tipo"], nombres)
        R["pasos"].append(q)
    for f in D["focos"]:
        R["focos"].append({**f, "col": col(f["linea"], f["col"]), "colFin": col(f["lineaFin"], f["colFin"]),
                           "despues": [traduce(g, nombres, trozos, avisa) for g in f["despues"]]})
    for m in D["mensajes"]:
        R["mensajes"].append({**m, "col": col(m["linea"], m["col"]), "texto": traduce(m["texto"], nombres, trozos, avisa)})
    return R


def genera(destino=None, calla=False):
    total = cambiadas = 0
    avisos = []
    if destino:
        (Path(destino) / "trazas").mkdir(parents=True, exist_ok=True)
    for q, c in parejas():
        a, b = list(visores(q)), list(visores(c))
        if len(a) != len(b):
            raise SystemExit(f"{c.name}: {len(b)} visualizadores, y {len(a)} en español")
        for i, ((pes, ces), (pen, cen)) in enumerate(zip(a, b), 1):
            donde, archivo = f"{c.stem}-{i}", f"datos/trazas/{c.stem}-{i}.json"
            if cen.get("archivo") != archivo:
                raise SystemExit(f"{c.name}: el visualizador {i} pide {cen.get('archivo')} y su traza es {archivo}")
            D = json.loads((RAIZ / ces["archivo"]).read_text(encoding="utf-8"))
            if D["codigo"] != pes:
                raise SystemExit(f"{q.name}: la traza {i} se grabó con otro programa: hay que pasar «npm run trazas»")
            nombres, textos = cambio(pes, pen, donde)
            mal = set(nombres.values()) & {p[1] for p in piezas(pes) if p[0] == "nom"} - set(nombres)
            if mal:
                raise SystemExit(f"{donde}: {mal} ya estaba en el programa")
            trozos, mios = textos_de_programa(textos), []
            R = sustituye(D, pes, pen, columnas(pes, pen), nombres, trozos, donde, mios.append)
            vuelta = sustituye(R, pen, pes, columnas(pen, pes), {v: k for k, v in nombres.items()}, {v: k for k, v in trozos.items()}, donde)
            if vuelta != D:
                raise SystemExit(f"{donde}: al deshacer el cambio no sale la grabación española")
            resto = json.dumps(R, ensure_ascii=False)
            quedan = [k for k in [*nombres, *trozos] if k not in nombres.values() and re.search(rf"(?<!\w){re.escape(k)}(?!\w)", resto)]
            if quedan:
                raise SystemExit(f"{donde}: queda en español en la traza: {quedan}")
            avisos += [f"{donde}: línea larga o partida con nombres cambiados: {l}" for l in dict.fromkeys(mios)]
            total += 1
            cambiadas += R != D
            if destino:
                (Path(destino) / "trazas" / f"{donde}.json").write_text(json.dumps(R, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    if not calla:
        print(f"{total} trazas en inglés, {cambiadas} con algo distinto de la española")
        print("\n".join(avisos))
    return avisos


if __name__ == "__main__":
    genera(sys.argv[1] if len(sys.argv) > 1 else None)
