"""bloques.py · cada bloque de código de los capítulos es el mismo programa en los dos idiomas, y los de Coq se pasan por Coq.

    python3 en/comprobaciones/bloques.py [RUTA/DE/coqc]

Se parten en piezas: los números, los signos y las palabras del lenguaje tienen que ser los mismos y estar en el mismo orden; solo
cambian los nombres (uno a uno en cada bloque), los textos y los comentarios. Mira todos: Lean, Coq, Isabelle y las salidas, también
los que van dentro de una lista. Los de Isabelle no se pueden ejecutar aquí.
"""
import re, subprocess, sys, tempfile
from pathlib import Path

EN = Path(__file__).resolve().parent.parent
RAIZ = EN.parent
sys.path.insert(0, str(EN))
sys.dont_write_bytecode = True
import graba

COM = {"coq": r"\(\*.*?\*\)", "isabelle": r"\(\*.*?\*\)", "lean": r'--[^\n]*|/-.*?-/|"[^"\n]*"'}
fallos, nombres = [], {}


def bloques(t):
    return [(m[2], "".join(l[len(m[1]):] if l.strip() else l for l in m[3].splitlines(True)))
            for m in re.finditer(r"^( *)```(\w+)\n(.*?)^ *```", t, re.S | re.M)]


def piezas(s, leng):
    for m in re.finditer(rf"(?P<com>{COM[leng]})|(?P<nom>[^\W\d][\w'₀-₉]*)|(?P<num>\d+)|(?P<esp>\s+)|(?P<otro>.)", s, re.S):
        if m.lastgroup != "esp":
            yield m.lastgroup, m.group()


def compara(a, b, leng, donde):
    A, B, d = list(piezas(a, leng)), list(piezas(b, leng)), {}
    if len(A) != len(B):
        return fallos.append(f"{donde}: no son las mismas piezas ({len(A)} y {len(B)})")
    for (k, x), (l, y) in zip(A, B):
        if k != l or k in ("num", "otro") and graba.CIFRAS.get("27-rsa-7", {}).get(x, x) != y and x != y:
            return fallos.append(f"{donde}: «{x}» en español, «{y}» en inglés")
        if k == "nom" and d.setdefault(x, y) != y:
            fallos.append(f"{donde}: «{x}» se traduce de dos maneras: «{d[x]}» y «{y}»")
    if len(set(d.values())) != len(d):
        fallos.append(f"{donde}: dos nombres acaban siendo el mismo")
    for x, y in d.items():
        if x != y:
            nombres.setdefault(leng, {}).setdefault(x, set()).add(y)


coqc = sys.argv[1] if len(sys.argv) > 1 else None
cuenta, coq = {}, [0, 0]
for q, c in graba.parejas():
    A, B = bloques(q.read_text(encoding="utf-8")), bloques(c.read_text(encoding="utf-8"))
    if [x for x, _ in A] != [x for x, _ in B]:
        fallos.append(f"{c.name}: no hay los mismos bloques")
        continue
    for i, ((leng, a), (_, b)) in enumerate(zip(A, B), 1):
        cuenta[leng] = cuenta.get(leng, 0) + 1
        if leng == "text":                               # dibujos hechos con letras y salidas de la terminal: los mismos números y las mismas líneas
            if re.findall(r"\d+", a) != re.findall(r"\d+", b) or a.count("\n") != b.count("\n"):
                fallos.append(f"{c.name}, bloque {i} (text): otros números u otras líneas")
            continue
        compara(a, b, leng, f"{c.name}, bloque {i} ({leng})")
        if leng == "coq" and coqc:
            r = []
            for p in (a, b):
                with tempfile.TemporaryDirectory() as t:
                    (Path(t) / "prog.v").write_text(p, encoding="utf-8")
                    s = subprocess.run([coqc, "-q", "prog.v"], cwd=t, capture_output=True, text=True)
                    r.append((s.returncode, s.stdout, s.stderr))
            coq[0] += 1
            coq[1] += r[1][0] == 0
            d = {x: y for (k, x), (_, y) in zip(piezas(a, leng), piezas(b, leng)) if k == "nom"}
            esperado = re.sub(r"[^\W\d][\w']*", lambda m: d.get(m[0], m[0]), r[0][1])
            fin = lambda s: re.sub(r"characters \d+-\d+", "", s)
            if r[0][0] != r[1][0] or " ".join(esperado.split()) != " ".join(r[1][1].split()):
                fallos.append(f"{c.name}, bloque {i}: Coq no dice lo mismo: {r[0]} / {r[1]}")
            if r[1][0]:
                print(f"  {c.name}, bloque {i}: Coq da un error en los dos idiomas: {' '.join(fin(r[1][2]).split())[:200]}")
print("bloques:", cuenta)
if coqc:
    print(f"Coq: {coq[0]} bloques en los dos idiomas, {coq[1]} pasan enteros")
for l, d in nombres.items():
    print(f"nombres ({l}):", " · ".join(f"{x}→{'/'.join(sorted(y))}" for x, y in sorted(d.items())))
print("\n".join(fallos) or "sin diferencias")
raise SystemExit(bool(fallos))
