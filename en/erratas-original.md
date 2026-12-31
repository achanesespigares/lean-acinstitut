# Erratas del original (Lean 4)

Lo que está mal o despista en el libro en español, visto al traducirlo y al releerlo. El español no se toca: se corrige cuando Tony lo diga.
En inglés ya está bien, salvo donde se dice. «Comprobado» = ejecutado con Lean 4.36.0 (sin Mathlib) o con Coq 8.18, o mirado en las trazas del libro.

## En varios sitios

- **El editor oficial.** El libro dice que live.lean-lang.org usa «la misma versión que el libro» (capítulo 0, página del laboratorio). El 31 de diciembre de 2026 ya va por Lean 4.37.1. El laboratorio lo avisa solo; el texto, no.
- **Capítulo 23 abre `simp`, `omega` y `decide`.** El 13 promete que abre `linarith`, el 14 que abre `ring`, y el 1 que la parte V explica `norm_num`: no salen.
- **La cabecera de la web** desborda de 320 a 355 px, de 525 a 580 y de 640 a 875. El mapa del sitio lleva `http://pre.render` en lugar de la dirección, y las páginas dicen `<html lang="en">`.
- **El laboratorio** enseña el nombre del apartado con los acentos graves y los asteriscos de Markdown («Por qué *n* + 0 sí…»).

## Capítulo 0 · Cómo leer este libro

- **El visualizador.** Con 3*k*², «Lean marcaría el error en esa línea»: cuando `ring` no cierra, en su línea solo deja un aviso informativo; el error («unsolved goals») sale en la del enunciado. (Se ve en la traza 14-ring-2).

## Capítulo 1 · Lean como calculadora

- **Apartado 1 y nota 5.** «Los teoremas sobre la división piden que el divisor no sea 0»: muchos no. `Nat.div_add_mod` y `Nat.div_le_self` no llevan condición. Comprobado.
- **Apartado 5.** `#eval` enseña *una* sucesión que define el real, no «la» sucesión: muchas dan el mismo.
- **Tres lenguajes.** En Isabelle basta dar el tipo una vez en cada cuenta, no «de cada número», como hace el propio código del recuadro.

## Capítulo 2 · Funciones y definiciones

- **Apartado 5.** «Toda función tiene que terminar»: las que se definen con `def` a secas. `partial def` se acepta. Comprobado.
- **Tres lenguajes.** «El siguiente de *m*» se escribe `S m` y, en la misma frase, `Suc n`: cambia la letra.

## Capítulo 3 · Proposiciones y pruebas

- **La pregunta.** «La grieta del capítulo anterior» (*n* + 0 = *n*) es la del capítulo 1.
- **Apartado 1 y Conexiones.** «Con ∀ no se puede calcular»: solo si los casos son infinitos. `∀ n < 5, n + 0 = n` sale con `decide`. Comprobado.

## Capítulo 4 · El panel de metas

- **Apartado 2.** «Avisa si el punto acaba sin cerrarla»: no es un aviso, es un error. Comprobado.

## Capítulo 5 · Reescribir

- **La idea.** «Al terminar, `rw` prueba `rfl`»: prueba uno rápido (`with_reducible rfl`), que no abre definiciones. `rw [h]` deja abierta `b + 0 = b`. Comprobado.
- **Apartado 2.** «Una hipótesis es una igualdad»: puede serlo.
- **Apartado 4.** `simp` no sabe «cientos» de igualdades, sino miles.
- **Conexiones.** «`rw` con `←` y `at` volverá en todos los capítulos de matemáticas»: `←` solo vuelve en el 26 y el 27, y `at`, en el 8, el 18 y el 27.
- **Tres lenguajes.** Isabelle sí tiene algo como `rw`: el método `subst`. (Sin ejecutar: aquí no hay Isabelle).

## Capítulo 6 · Implicación y conjunción

- **Apartado 1.** `linarith` «funciona en ℝ, en ℚ y en ℤ»: también con naturales, y el libro lo usa así en el capítulo 8. (En inglés, igual que en español).

## Capítulo 7 · Disyunción y casos

- **La pregunta.** «¿Cómo elige Lean un lado de una “o”?»: lo eliges tú, como dice el apartado 1.
- **Apartado 2.** `inl` e `inr` no son «in left» e «in right», sino *left injection* y *right injection*.
- **Apartado 4.** El segundo ejemplo es solo una de las dos direcciones de la propiedad distributiva. Y lo que añade `rintro` son los patrones de `rcases`: `intro` también admite patrones, sin la barra. Comprobado.
- **Apartado 5.** `Classical.em` es de Lean, no de Mathlib. Comprobado.

## Capítulo 8 · Negación y absurdo

- **Punto de partida.** «La más antigua de las técnicas de demostración» no se puede asegurar. Y la prueba de Euclides solo usa el absurdo en un paso. (De memoria: conviene mirarlo).
- **Apartado 5.** «En las dos se aplica una negación a otra»: solo en la segunda.

## Capítulo 9 · Para todo y existe

- **Apartado 4.** Entre los dos enunciados no cambia solo el orden, también la relación (> y ≥). (En inglés, igual).
- **Conexiones.** «La tabla está completa»: falta ↔, que se usa después. (En inglés, igual).

## Capítulo 10 · Igualdad y `calc`

- **Conexiones.** `calc` vuelve en los límites y en la continuidad, no en las derivadas.

## Capítulo 11 · Inducción

- **Apartado 2.** El `sorryAx` del capítulo 3 salía al preguntar por `usa`, no por `suma_formula`.
- **Apartado 3.** «`omega` no sabe nada de potencias»: demuestra solo `2 ^ (k+1) = 2 ^ k * 2`. Comprobado. (Lo de que no sabe que 2ᵏ > 0 sí es verdad).
- **Conexiones.** `sum_range_succ` no vuelve en la parte IV, y la inducción vuelve en el 12 y el 13, no en el 15.

## Capítulo 12 · Divisibilidad y primos

- **Apartado 2.** «Con `obtain`, `use` y `ring` se demuestra cualquier propiedad»: muchas, no cualquiera.
- **Apartado 4.** 97 «no tiene divisores entre 2 y 97»: el 97 está ahí y lo divide.
- **Apartado 5 y nota 9.** «El menor divisor» de un número es 1; falta «distinto de 1».
- **La grieta.** «Elevar al cuadrado conserva el orden solo si los números son positivos»: −1 < 2 y 1 < 4. Solo está asegurado si no son negativos.

## Capítulo 13 · Desigualdades

- **Apartado 1.** La frase del producto por un negativo («… ≥ 0… al revés») no se entiende.
- **Apartado 4.** «Con *a* = −3 y *b* = 2 es falso»: lo falso es *a*² ≤ *b*²; la desigualdad del programa sí se cumple.
- **La grieta, y Punto de partida del 14.** `ring` «ha aparecido en casi todos los capítulos»: en seis de trece.

## Capítulo 14 · Álgebra con `ring`

- **Apartado 1.** «Nunca tarda mucho»: con exponentes grandes, sí.
- **Apartado 2, visualizador.** «Ninguna de las dos es cierta en cualquier anillo»: *a* + *b* − *b* = *a* sí lo es (falla en ℕ, que no es un anillo).
- **Apartado 4.** Con `h1 + h2` no «falta la mitad»: la combinación es el doble de la que hace falta.
- **Apartado 5.** Lo que `ring` rechaza en el programa es `a * b = b * a`, no la fórmula de cuatro términos. Y `ring` no pide un anillo conmutativo: le basta un semianillo, y por eso funciona en ℕ. (Esto último, en inglés, igual).
- **Solucionario, 6.** «Es falsa para *b* = 0»: si además *a* ≠ 0.

## Capítulo 15 · Congruencias y Fermat

- **La pregunta.** «¿Cómo se demuestra el pequeño teorema de Fermat?»: el capítulo lo usa, no lo demuestra. (En inglés, igual).
- **Apartado 4.** `ZMod.pow_card` no es «más fuerte»: es la misma afirmación sin la condición *a* ≠ 0.
- **Visualizador 5.** (*a* + *b*)ᵖ = *a*ᵖ + *b*ᵖ «solo es cierto módulo un primo»: también vale módulo 561.
- **Tres lenguajes.** «Lean necesita `norm_num`» para 2¹⁰⁰ mod 7: `decide` y `rfl` también lo demuestran. Comprobado.

## Capítulo 17 · Funciones: inyectiva y sobreyectiva

- **Tres lenguajes.** En Rocq, quien aplica la función es `intros`, no `lia`; sin eso, `lia` falla. Comprobado.

## Capítulo 18 · Sucesiones y límites

- **Apartado 2.** El `₀` de `div_lt_iff₀` no indica «cuerpos ordenados», sino estructuras con un cero.
- **Tabla.** ∀ *n* ≥ *N* no son «los términos siguientes»: también cuenta el *N*.
- **Tres lenguajes.** La flecha de Isabelle para el límite no es la que se imprime (`⟶` es la implicación). (De memoria: conviene mirarlo en el editor).
- **Solucionario, 8.** «Los reales cumplen las dos cosas»: `[l.NeBot]` habla del filtro, no de los reales.

## Capítulo 19 · Continuidad y derivadas

- **Apartado 4.** En `ConvexOn`, el segmento «nunca queda por debajo» de la gráfica; puede ir por encima o tocarla.
- **La grieta.** `tendsto_one_div_add_atTop_nhds_zero_nat` es del capítulo 18, no de «este capítulo».

## Capítulo 20 · Buscar en Mathlib

- **Apartado 4.** «Lo encontró `exact?`» de `mul_le_mul_of_nonneg_right`: no sale en ningún programa del libro.

## Capítulo 21 · Proposiciones como tipos

- **Apartado 4.** `Eq.refl` no es «el nombre completo de `rfl`»: `rfl` es una definición que lo usa. Comprobado. Y «una prueba de “existe” siempre lleva un ejemplo dentro» no vale con lógica clásica, como explica el capítulo 24.

## Capítulo 22 · Tipos dependientes y universos

- **Apartado 1.** «`Prop` y `Type` están en el primer piso habitable»: quienes viven en `Type` son `ℕ` y `Prop`; `Type` vive en `Type 1`.
- **Apartado 4.** «∃ *n*, Even *n* del capítulo 21»: allí el ejemplo es ∃ *n*, *n* + *n* = 6.
- **Apartado 5.** La impredicatividad de `Prop` no da paradojas porque no se pueden sacar datos de una prueba; la irrelevancia, sola, no es la causa.

## Capítulo 23 · Qué hacen `simp`, `omega` y `decide`

- **Punto de partida y Conexiones.** `omega` cierra metas desde el capítulo 4, no desde el 11; `decide`, desde el 1 (en el 7 no sale).
- **Apartado 4.** «Las 184 000 afirmaciones del capítulo 20»: el 20 dice «unos 180 000».
- **Apartado 5.** «`decide` con números enormes es lento»: `10 ∣ 10^200` sale al momento. Lo lento son miles de casos. Comprobado. Y el texto llama al axioma `ax_1_1` y el visualizador lo enseña como `ax_1`: depende de cómo se ejecute Lean.
- **Tres lenguajes.** «Los tres tienen un procedimiento de decisión»: `omega` todavía no lo es, como dice el apartado 2.

## Capítulo 24 · El núcleo y los axiomas

- **Apartado 4.** «La prueba se apoya en Lean y en nada más»: si se apaga el núcleo (`set_option debug.skipKernelTC true`), se cuela un teorema falso y `#print axioms` no lo ve; un comprobador externo, sí. Comprobado. (En inglés, igual: es un caso muy raro).

## Capítulo 25 · Tus propias tácticas

- **Apartado 4 y Conexiones.** Lo que se amplía con `macro_rules` no es `get_elem_tactic`, sino `get_elem_tactic_extensible`. Comprobado en el código de Lean.
- **Apartado 5.** `isDefEq` no es «la misma comparación que hace el núcleo»: son dos programas, y pueden no coincidir. Comprobado.
- **Solucionario, 8.** «La única forma de colar algo falso es un axioma»: lo mismo que en el capítulo 24.

## Capítulo 26 · Demostrar que el fabricante funciona

- **Paso 2.** Que el discriminante sea un cuadrado hace las raíces racionales, no enteras (2*x*² − 7*x* + 3: discriminante 25, raíces 1/2 y 3). Aquí son enteras porque se eligieron así. Y «cada paso apoya» → «se apoya».
- **Paso 6.** «Cualquier *b* entero»: *b* es un vector de enteros. «Gauss no da fracciones»: la solución no las tiene; los pasos intermedios, a veces sí.
- **La grieta.** «La respuesta es el teorema de Euler»: es solo el principio; el «siempre» necesita Fermat con cada primo y los restos chinos, como cuenta el 27.

## Capítulo 27 · RSA demostrado

- **La idea y paso 5.** El 61 «funciona, sin explicación»: el reto 8 del capítulo de Sage lo explica.
- **Paso 3.** El enunciado con ∀ lo escribe `#check @Nat.ModEq.pow_totient`, con la arroba.
- **El final del libro.** «Con este proyecto termina el libro, y la colección»: después hay más libros.

## Sin comprobar

Hace falta Mathlib y no hay grabación: el ejercicio 7 del capítulo 15 (`(2 : ZMod 341) ^ 340 = 1` con `decide`), lo que contestan `hint` y `rw?` en el 20, la respuesta 5 del 25 y la 7 del 26. Tampoco el código de Isabelle.
