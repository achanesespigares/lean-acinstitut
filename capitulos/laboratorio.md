---
title: Laboratorio de Lean
subtitle: Elige una demostración y mírala pensar
description: Laboratorio del libro Mirar y ver · Lean 4. Las demostraciones de los capítulos, táctica a táctica, con lo que cambia en el panel de metas en cada paso, y un botón para seguir en el editor oficial de Lean.
site:
  hide_outline: true
---

Elige una demostración del libro y recórrela táctica a táctica. A un lado está el código, con la táctica de cada paso resaltada. Al otro, el panel de metas, con lo que ha cambiado: la hipótesis que aparece, la que se va, la parte de la meta que reescribe `rw`, la meta que se cierra. Cuando quieras cambiar algo, **Ahora inténtalo tú ↗** abre la misma demostración en el editor oficial de Lean para que escribas la tuya.

::::{div}
:class: col-page-right
```{anywidget} ../widgets/laboratorio.mjs
{"config":{}}
```
::::

## Cómo funciona

- **Paso ▶** aplica la siguiente táctica (en las demostraciones sin tácticas, como las de `#eval`, la siguiente orden, y lo que contesta Lean sale en **Mensajes de Lean**), **◀** vuelve atrás y **Reproducir** avanza solo. Con el teclado: → y ← para moverte, P para reproducir, Inicio para volver al principio.
- **Dos vistas.** En **Panel** ves el estado después de cada táctica, con los cambios marcados, y una cinta con todas las tácticas para saltar a cualquiera. En **Película** cada estado es un fotograma: ves la demostración entera de un vistazo y la recorres con la barra o tocando un fotograma. Se cambia con el interruptor o con la tecla V, y la vista elegida se recuerda.
- **Cómo se marcan los cambios.** Lo nuevo va en verde, lo que se va sale tachado y lo que cambia va en ámbar, con lo de antes en pequeño encima. Las fichas resumen el paso: «+ h : n = 3», «− h», «✓ meta cerrada», «se parte en 2 metas».
- **Modo predicción.** Antes de enseñar el resultado de cada táctica, el laboratorio te pregunta qué cambiará. Piénsalo y pulsa **Paso ▶**.
- **Proyectar** (tecla F) pone el laboratorio a pantalla completa para la clase.
- **No hay nada que instalar ni nada que esperar.** Lean ha comprobado cada demostración al construir el libro y ha guardado el panel después de cada táctica. El laboratorio solo lo reproduce, así que funciona igual en el móvil.
- **Ahora inténtalo tú ↗** abre la demostración en [live.lean-lang.org](https://live.lean-lang.org), con Lean 4.36.0 y Mathlib, la misma versión que el libro. Allí sí funciona Lean de verdad, en un servidor: cambia una táctica, pon el cursor al final de una línea y mira el panel de la derecha.
- **Al abrir el editor**, sale un recuadro rosa («Don't trust proofs…») que tapa el panel de la derecha. Ciérralo con la ✕ o con «Don't show this again». Después pon el cursor en una línea y lee la respuesta de Lean en ese panel.
- **Los colores del editor.** Lean subraya cada línea según lo que tenga que decir. Un subrayado **azul** es un mensaje, por ejemplo el resultado de un `#eval`: no es un error. Un subrayado **amarillo** es un aviso: Lean acepta la línea, pero algo no encaja (un `sorry`, por ejemplo). Un subrayado **rojo** es un error: esa línea no se acepta.
- **En el libro →** te lleva al apartado del capítulo donde se explica esa demostración.

Están todas las demostraciones del libro: las cinco partes y los dos proyectos. En la lista van por partes y por capítulos, con el capítulo en el que estás abierto. Las que el libro marca «A fondo» llevan la misma cápsula negra. Las que tienen un error a propósito te lo dicen junto al botón del editor: allí puedes arreglarlas.
