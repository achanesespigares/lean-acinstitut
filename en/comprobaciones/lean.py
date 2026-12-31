"""lean.py · los programas en inglés, por Lean de verdad.

    python3 en/comprobaciones/lean.py RUTA/DE/lean          (el ejecutable de Lean 4.36.0; no hace falta Mathlib)

1. Los programas con visualizador se graban con el trazador del libro (herramientas/lean/Trazar.lean), cambiando «import Mathlib» por
   Mini.lean. Los que en español salen idénticos a la grabación del libro son los que no necesitan Mathlib: su versión en inglés tiene
   que salir idéntica a la traza inglesa (la de graba.py), meta a meta y mensaje a mensaje.
2. Los demás no se pueden grabar sin Mathlib, pero el programa español y el inglés tienen que fallar en el mismo sitio y con lo mismo.
3. Los bloques sin visualizador y las líneas de código sueltas de los solucionarios se elaboran en los dos idiomas: mismos mensajes.
Con Mathlib instalada, la comprobación entera es «python3 herramientas/trazar.py» sobre los capítulos en inglés.
"""
import json, re, shutil, subprocess, sys, tempfile
from pathlib import Path

EN = Path(__file__).resolve().parent.parent
RAIZ = EN.parent
sys.path.insert(0, str(EN))
sys.dont_write_bytecode = True
import graba

LEAN = Path(sys.argv[1]).resolve()
COMB = ("all_goals", "any_goals", "repeat", "repeat'", "try", "first", "iterate")


def corre(carpeta, *a):
    return subprocess.run([str(LEAN), *a], cwd=carpeta, capture_output=True, text=True, env={"LEAN_PATH": ".", "PATH": f"{LEAN.parent}:/usr/bin:/bin", "HOME": "/tmp"})


def sin_mathlib(p):
    return p.replace("import Mathlib", "import Mini", 1) if p.startswith("import Mathlib") else "import Mini " + p


def graba_con_lean(carpeta, programas):
    """{nombre: traza} con el trazador del libro, y el mismo repaso que hace trazar.py."""
    for n, p in programas.items():
        (carpeta / f"{n}.lean").write_text(sin_mathlib(p), encoding="utf-8")
    nombres, grupos, T = list(programas), {}, {}
    for n, p in programas.items():                       # Lean importa una vez por proceso: un proceso por cabecera
        grupos.setdefault(re.match(r"(?:import .*\n)*\s*", p)[0], []).append(f"{n}.lean")
    for archivos in grupos.values():
        r = corre(carpeta, "--run", "Trazar.lean", *archivos)
        if r.returncode:
            raise SystemExit("Lean ha fallado:\n" + r.stderr[-3000:])
    for n in nombres:
        D = json.loads((carpeta / f"{n}.json").read_text(encoding="utf-8"))
        es_comb = lambda q: "<;>" in q["tactica"] or q["tactica"].split()[0] in COMB
        P = D["pasos"]
        D["pasos"] = [p for p in P if p["tactica"].strip() != "<;>" and not any(
            q is not p and es_comb(q) and q["linea"] == p["linea"] == q["lineaFin"] and q["col"] <= p["col"] and p["colFin"] <= q["colFin"] for q in P)]
        T[n] = {k: D[k] for k in ("pasos", "focos", "mensajes")}
    return T


def sueltos(ruta):
    """Los bloques ```lean sin visualizador (también dentro de listas) y el código suelto que es una orden entera."""
    t = ruta.read_text(encoding="utf-8")
    con = {p for p, _ in graba.visores(ruta)}
    salida = []
    for m in re.finditer(r"^( *)```lean\n(.*?)^ *```", t, re.S | re.M):
        p = "".join(l[len(m[1]):] if l.strip() else l for l in m[2].splitlines(True))
        if p not in con:
            salida.append(p)
    fuera = re.sub(r"^ *```.*?^ *```", "", t, flags=re.S | re.M)
    salida += [c for c in re.findall(r"(?<!`)`((?:example|theorem|def|#eval|#check|macro|abbrev)\b[^`\n]*)`(?!`)", fuera)
               if (":=" in c or c.startswith("#")) and c.split()[1:] not in ([], ["@Nat.ModEq.pow_totient"])]   # una orden sola no es un programa; esa solo sale en inglés
    return salida


def main():
    tmp = Path(tempfile.mkdtemp(prefix="lean-en-"))
    shutil.copy(EN / "comprobaciones" / "Mini.lean", tmp)
    shutil.copy(RAIZ / "herramientas" / "lean" / "Trazar.lean", tmp)
    r = corre(tmp, "-o", "Mini.olean", "Mini.lean")
    if r.returncode:
        raise SystemExit(r.stdout + r.stderr)
    graba.genera(tmp / "en", calla=True)
    ES, IN, grabado, cambios = {}, {}, {}, {}
    for q, c in graba.parejas():
        for i, ((pes, ces), (pen, _)) in enumerate(zip(graba.visores(q), graba.visores(c)), 1):
            n = f"{c.stem}-{i}"
            ES[n], IN[n], cambios[n] = pes, pen, graba.cambio(pes, pen, n)
            grabado[n] = json.loads((RAIZ / ces["archivo"]).read_text(encoding="utf-8"))
    (tmp / "a").mkdir(); (tmp / "b").mkdir()
    for d in "ab":
        for f in ("Mini.olean", "Trazar.lean"):
            shutil.copy(tmp / f, tmp / d)
    A, B = graba_con_lean(tmp / "a", ES), graba_con_lean(tmp / "b", IN)
    fallos, iguales, mismos = [], [], 0
    for n in ES:
        ingles = json.loads((tmp / "en" / "trazas" / f"{n}.json").read_text(encoding="utf-8"))
        if all(A[n][k] == grabado[n][k] for k in A[n]):
            iguales.append(n)
            for k in B[n]:
                if B[n][k] != ingles[k]:
                    fallos.append(f"{n}: Lean graba otra cosa en inglés ({k})")
            continue
        # sin Mathlib no sale lo del libro: que al menos salga lo mismo en los dos idiomas, cambiando los nombres
        nombres, textos = cambios[n]
        R = graba.sustituye({**A[n], "codigo": ES[n]}, ES[n], IN[n], Todo(graba.columnas(ES[n], IN[n])), nombres, graba.textos_de_programa(textos), n)
        quita = lambda T: json.dumps([[{k: v for k, v in p.items() if k not in ("col", "colFin")} for p in T[c]] for c in ("pasos", "mensajes")], ensure_ascii=False)
        if limpia(quita(R), nombres) == limpia(quita(B[n])):
            mismos += 1
        else:
            fallos.append(f"{n}: sin Mathlib, el español y el inglés no dan lo mismo:\n   {quita(R)[:1500]}\n   {quita(B[n])[:1500]}")
    print(f"{len(ES)} programas con visualizador: {len(iguales)} grabados de nuevo con Lean, sin Mathlib, idénticos a las trazas; {mismos} necesitan Mathlib y sin ella se paran igual en los dos idiomas")

    total = bien = 0
    for q, c in graba.parejas():
        a, b = sueltos(q), sueltos(c)
        if len(a) != len(b):
            fallos.append(f"{c.name}: {len(b)} programas sueltos y {len(a)} en español")
            continue
        for i, (x, y) in enumerate(zip(a, b), 1):
            total += 1
            m = []
            for d, p in (("a", x), ("b", y)):
                (tmp / d / "suelto.lean").write_text(sin_mathlib(p), encoding="utf-8")
                r = corre(tmp / d, "--json", "suelto.lean")
                m.append([json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")])
            nombres, textos = graba.cambio(x, y, f"{c.stem}, suelto {i}")
            tr = lambda s: limpia(graba.traduce(s, nombres, graba.textos_de_programa(textos)), nombres)
            va, vb = ([(z["severity"], z["pos"]["line"], f(z["data"])) for z in w] for w, f in zip(m, (tr, limpia)))
            if va != vb:
                fallos.append(f"{c.stem}, suelto {i}: {va} / {vb}")
            bien += not any(z["severity"] == "error" for z in m[1])
    print(f"{total} programas sueltos: mismos mensajes en los dos idiomas; {bien} funcionan sin Mathlib")
    print("\n".join(fallos) or "sin diferencias")
    print("Con Lean de base:", " ".join(iguales))
    raise SystemExit(bool(fallos))


class Todo(dict):
    """Las columnas de lo que solo sale cuando falta Mathlib (una pieza a medias) no se comparan."""
    def __contains__(self, k): return True
    def __missing__(self, k): return k


def limpia(s, nombres={}):
    s = re.sub(r"`(tactic\w+)`", lambda m: "`" + graba.tipo(m[1], nombres) + "`", s)
    return re.sub(r"\?m\.\d+|_uniq\.\d+|Mini\b|suelto\b|\s+", " ", s)


if __name__ == "__main__":
    main()
