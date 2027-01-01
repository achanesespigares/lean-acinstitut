---
title: RSA proved
subtitle: A guided project. Why decrypting always returns the message, for any message and any pair of primes
---

```{anywidget} ../widgets/rutas.mjs
{}
```

## The project

The second-to-last chapter of the SageMath book put together a **toy RSA for the classroom**. With the primes 61 and 53, the public key was *n* = 3233 and *e* = 17, and the private key was *d* = 2753. The message 65 was encrypted as 65¹⁷ mod 3233 = 2790, and decrypting it, 2790²⁷⁵³ mod 3233, brought 65 back.

Sage checked it with a few messages: 65, 7, 3000, HELLO CLASS. And in the step about Euler it found something odd: with the message 61, Euler's calculation didn't give 1 (it gave 1220), and even so 61 came back intact.

In this project we prove in Lean what Sage could only check:

- that Sage's keys are properly made;
- Euler's theorem, which is the reason RSA works;
- that decrypting returns the message, first for the messages with no common factors with *n*;
- why 61 comes back too;
- and the full theorem: **for any message and any pair of different primes**, decrypting undoes what encrypting did.

Everything you need is already in the book: congruences and Fermat (Chapter 15), `calc` (Chapter 10), cases (Chapter 7) and `decide` (Chapter 23).

## The idea

| | Sage (the SageMath book) | Lean (this project) |
|---|---|---|
| The keys | `inverse_mod(17, 3120)` gives 2753 | 17 · 2753 = 1 + 15 · 3120, and φ(3233) = 3120 proved |
| Encrypting 65 | `power_mod(65, 17, 3233)` gives 2790 | `decide +kernel` checks it |
| Decrypting | It's tried with a few messages | A theorem for every message *m* |
| Euler | 65³¹²⁰ mod 3233 = 1 | `Nat.ModEq.pow_totient`, for every *m* coprime to *n* |
| The message 61 | It works, and a challenge asks why | Fermat for each prime, and the Chinese remainder theorem |

:::{important} Why RSA works
The keys satisfy *e*·*d* = 1 + *k*·(*p* − 1)(*q* − 1). Encrypting and then decrypting means raising to *e* and then to *d*, that is, raising to *e*·*d*. And by Fermat, raising to 1 + *k*·(*p* − 1) changes nothing modulo *p*. The same is true modulo *q*. And if it changes nothing modulo *p* and nothing modulo *q*, it changes nothing modulo *p*·*q* either.
:::

## Step 1 · The keys

**Aim:** check Sage's keys and prove that φ(3233) = 3120.

:::{tip} Predict
φ(*n*) counts the numbers from 1 to *n* with no common factors with *n*. If *n* = *p*·*q* with *p* and *q* different primes, what is φ(*n*)?
:::

```lean
import Mathlib

example : Nat.Prime 61 := by norm_num
example : Nat.Prime 53 := by norm_num
example : 61 * 53 = 3233 := by norm_num
example : Nat.gcd 17 3120 = 1 := by norm_num
example : 17 * 2753 = 1 + 15 * 3120 := by norm_num

theorem phi_n : Nat.totient 3233 = 3120 := by
  rw [show 3233 = 61 * 53 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Sage's keys","etiqueta":"project · Nat.Prime · totient","idea":"Sage's keys, checked: 61 and 53 are primes, *n* = 3233, *e* = 17 has no common factors with 3120, and *e*·*d* = 1 + 15 · 3120. And φ(3233) = φ(61)·φ(53) = 60 · 52 = 3120.","notas":{"1":"61 is prime: `norm_num` knows how to check it.","2":"So is 53.","3":"*n* = 61 · 53 = 3233.","4":"gcd(17, 3120) = 1: that's why 17 has an inverse modulo 3120.","5":"And the inverse is 2753: 17 · 2753 = 46801 = 1 + 15 · 3120.","6":"φ(3233): you write 3233 as 61 · 53 and apply two rules, φ(*a*·*b*) = φ(*a*)·φ(*b*) if *a* and *b* are coprime, and φ(*p*) = *p* − 1 if *p* is prime.","7":"The first rule asks for 61 and 53 to be coprime…","8":"…the second asks for 61 to be prime…","9":"…and for 53 to be prime. That leaves 60 · 52 = 3120, and `rw` closes it by calculating."}},"archivo":"datos/trazas/27-rsa-1.json"}
```

- `Nat.totient n` is φ(*n*), Euler's function: how many numbers from 1 to *n* have no common factors with *n*. In Sage it exists as `euler_phi`.
- `Nat.totient_mul` asks for the two factors to be coprime, and `Nat.totient_prime` asks for the number to be prime. `norm_num` checks the three conditions inside each `(by …)`.
- `show 3233 = 61 * 53 from rfl` changes the number into its factorization: Lean accepts it because the calculation gives the same thing.

**Check:** in Sage, φ = 60 · 52 = 3120, `gcd(17, 3120)` gave 1 and `inverse_mod(17, 3120)` gave 2753, with *k* = 15.

## Step 2 · Encrypting and decrypting

**Aim:** check Sage's calculations in Lean: 65 → 2790 → 65.

```lean
import Mathlib

example : 2790 ^ 2753 % 3233 = 65 := by
  norm_num

example : 65 ^ 17 % 3233 = 2790 := by
  decide +kernel

example : 2790 ^ 2753 % 3233 = 65 := by
  decide +kernel

example : 7 ^ 17 % 3233 = 2369 := by
  decide +kernel

example : 2369 ^ 2753 % 3233 = 7 := by
  decide +kernel
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"65 → 2790 → 65","etiqueta":"project · decide +kernel","espera_error":true,"idea":"`norm_num` doesn't raise to exponents greater than 256: it warns you and leaves the goal. `decide +kernel` passes the calculation to Lean's kernel, which does it with big numbers, and closes it.","notas":{"1":"`norm_num` refuses: the exponent 2753 is over the limit of 256. It warns you and leaves the goal open.","2":"Encrypting: 65¹⁷ mod 3233 = 2790. The kernel does the calculation.","3":"Decrypting: 2790²⁷⁵³ mod 3233 = 65. A number with more than nine thousand digits, and the kernel calculates it.","4":"Another message from Sage: 7 is encrypted as 2369…","5":"…and it comes back as 7."}},"archivo":"datos/trazas/27-rsa-2.json"}
```

- The warning from `norm_num` is literal: “exponent 2753 exceeds the threshold 256”. It's a safeguard so that it doesn't hang on enormous powers. You can raise the limit with `set_option exponentiation.threshold`, but here there's a more direct way.
- `decide +kernel` is the `decide` of Chapter 23 with one difference: it isn't the elaborator that does the calculation but the **kernel**, which has fast arithmetic for natural numbers (Chapter 24). Plain `decide` doesn't get there: on the second calculation it stops with “maximum recursion depth has been reached”.
- 2790²⁷⁵³ has more than nine thousand digits. The kernel calculates all of it and then divides. Checking is possible; what isn't possible is checking **every** message one by one. For that you need a theorem.

**Check:** Sage gave `power_mod(65, 17, 3233)` = 2790, then 65 on the way back, and 7 → 2369.

## Step 3 · Euler's theorem

**Aim:** use Euler's theorem: if *m* has no common factors with *n*, then *m*^φ(*n*) ≡ 1 (mod *n*).

```lean
import Mathlib

theorem phi_n : Nat.totient 3233 = 3120 := by
  rw [show 3233 = 61 * 53 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

example : 65 ^ 3120 ≡ 1 [MOD 3233] := by
  have h : Nat.Coprime 65 3233 := by norm_num
  have e := Nat.ModEq.pow_totient h
  rw [phi_n] at e
  exact e
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Euler, in one case","etiqueta":"project · Nat.ModEq.pow_totient","idea":"Euler's theorem generalizes Fermat's little theorem from Chapter 15: the exponent is no longer *p* − 1 but φ(*n*). It's enough that *m* and *n* have no common factors.","notas":{"1":"φ(3233) = 3120, as in step 1.","2":"Checking that 61 and 53 are coprime…","3":"…that 61 is prime…","4":"…and that 53 is prime.","5":"65 and 3233 have no common factors (3233 = 61 · 53, and 65 = 5 · 13).","6":"`norm_num` checks it.","7":"Euler, applied to 65 and 3233: it gives 65^φ(3233) ≡ 1.","8":"φ(3233) is replaced with 3120…","9":"…and that's exactly what was asked for."}},"archivo":"datos/trazas/27-rsa-3.json"}
```

- `Nat.ModEq.pow_totient` is Euler's theorem in Mathlib. Its statement, just as `#check @Nat.ModEq.pow_totient` prints it: `∀ {x n : ℕ}, x.Coprime n → x ^ n.totient ≡ 1 [MOD n]`.
- `≡ [MOD n]` is the congruence from Chapter 15: `a ≡ b [MOD n]` means `a % n = b % n`.
- Fermat's little theorem is the case where *n* is prime: φ(*p*) = *p* − 1.
- The hypothesis of being coprime is essential. With 61, which divides 3233, it fails. We'll see that in step 5.

**Check:** Sage calculated `power_mod(65, 3120, 3233)` = 1.

## Step 4 · Decrypting returns the message

**Aim:** prove that, if *e*·*d* = 1 + *k*·φ(*n*) and *m* has no common factors with *n*, then (*m*^*e*)^*d* ≡ *m* (mod *n*).

```lean
import Mathlib

theorem phi_n : Nat.totient 3233 = 3120 := by
  rw [show 3233 = 61 * 53 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

theorem decrypts (m n e d k : ℕ) (hm : Nat.Coprime m n)
    (hed : e * d = 1 + k * Nat.totient n) : (m ^ e) ^ d ≡ m [MOD n] := by
  have h := Nat.ModEq.pow_totient hm
  calc (m ^ e) ^ d = m * (m ^ Nat.totient n) ^ k := by
        rw [← pow_mul, hed, pow_add, pow_one, mul_comm k, pow_mul]
    _ ≡ m * 1 ^ k [MOD n] := (h.pow k).mul_left m
    _ = m := by rw [one_pow, mul_one]

example : (65 ^ 17) ^ 2753 ≡ 65 [MOD 3233] := by
  apply decrypts 65 3233 17 2753 15
  · norm_num
  · rw [phi_n]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Decrypting undoes encrypting","etiqueta":"project · calc · ModEq.pow · mul_left","idea":"(*m*^*e*)^*d* = *m*^(*e*·*d*) = *m*^(1 + *k*·φ) = *m* · (*m*^φ)^*k*. By Euler, *m*^φ ≡ 1, so all of it is ≡ *m* · 1^*k* = *m*.","notas":{"1":"φ(3233) = 3120, for the example at the end…","2":"…with the check that 61 and 53 are coprime…","3":"…that 61 is prime…","4":"…and that 53 is prime.","5":"Euler, for the *m* and the *n* of the theorem.","6":"A chain of equalities and congruences, with three links.","7":"First link: rewriting the power, step by step. The second, *m*^φ ≡ 1 raised to *k* and multiplied by *m*, is a term, with no tactic.","8":"Third link: 1^*k* = 1 and *m* · 1 = *m*.","9":"The case from Sage: the theorem is applied with *m* = 65, *n* = 3233, *e* = 17, *d* = 2753, *k* = 15. That leaves two goals.","10":"That 65 and 3233 are coprime.","11":"And that 17 · 2753 = 1 + 15 · φ(3233): with φ(3233) = 3120, it's a calculation, and `rw` closes it."}},"archivo":"datos/trazas/27-rsa-4.json"}
```

- The chain of rewrites in the first link: `← pow_mul` joins (*m*^*e*)^*d* into *m*^(*e*·*d*); `hed` changes *e*·*d* into 1 + *k*·φ; `pow_add` and `pow_one` separate *m* · *m*^(*k*·φ); and `mul_comm k` with `pow_mul` write it as (*m*^φ)^*k*.
- `h.pow k` raises the congruence *m*^φ ≡ 1 to *k*, and `.mul_left m` multiplies both sides by *m*. These are the rules from Chapter 15 for calculating with congruences as if they were equalities.
- This theorem holds for **any** *n*, not only for *n* = *p*·*q*. But it asks for *m* to have no common factors with *n*.

**Check:** the final example is Sage's round trip, 65 → 2790 → 65, proved without doing the calculation with nine thousand digits.

## Step 5 · The message 61

**Aim:** see that with *m* = 61 Euler fails but RSA works, and prove Fermat for **every** *m* modulo a prime.

```lean
import Mathlib

example : Nat.gcd 61 3233 = 61 := by norm_num

example : 61 ^ 3120 % 3233 = 1220 := by
  decide +kernel

example : (61 ^ 17) ^ 2753 % 3233 = 61 := by
  decide +kernel

theorem fermat (p m t : ℕ) (hp : p.Prime) : m ^ (1 + t * (p - 1)) ≡ m [MOD p] := by
  by_cases h : p ∣ m
  · have h0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
    calc m ^ (1 + t * (p - 1)) ≡ 0 ^ (1 + t * (p - 1)) [MOD p] := h0.pow _
      _ = 0 := by rw [zero_pow (by omega)]
      _ ≡ m [MOD p] := h0.symm
  · have hc : Nat.Coprime m p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    have hf := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hf
    calc m ^ (1 + t * (p - 1)) = m * (m ^ (p - 1)) ^ t := by
          rw [pow_add, pow_one, mul_comm t, pow_mul]
      _ ≡ m * 1 ^ t [MOD p] := (hf.pow t).mul_left m
      _ = m := by rw [one_pow, mul_one]
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The message 61, and Fermat without exceptions","etiqueta":"project · by_cases · Fermat","idea":"61 divides 3233, so Euler doesn't apply: 61³¹²⁰ mod 3233 = 1220. But raising to 1 + *t*·(*p* − 1) changes nothing modulo a prime *p*, **whatever** the number is: if *p* divides it, both sides are 0; if not, it's Fermat.","notas":{"1":"61 is a common factor of 61 and 3233.","2":"Euler fails: 61³¹²⁰ mod 3233 = 1220, not 1.","3":"And yet encrypting and decrypting returns 61.","4":"Fermat without exceptions: two cases, depending on whether *p* divides *m* or not.","5":"Case *p* ∣ *m*: then *m* ≡ 0 (mod *p*).","6":"A chain: *m*^(…) ≡ 0^(…), which is 0, which is ≡ *m*.","7":"0^(…) = 0, because the exponent 1 + … isn't 0…","8":"…(`omega` checks it). The last link, 0 ≡ *m*, is `h0` turned around.","9":"Case *p* ∤ *m*: then *m* and *p* are coprime.","10":"Euler for *m* and *p*…","11":"…with φ(*p*) = *p* − 1: it's the Fermat of Chapter 15.","12":"And the same chain as in step 4, with *p* − 1 instead of φ(*n*).","13":"Separate the power; the next link uses *m*^(*p* − 1) ≡ 1…","14":"…and at the end it's simplified. Fermat holds for every *m*."}},"archivo":"datos/trazas/27-rsa-5.json"}
```

- `by_cases h : p ∣ m` opens two cases: either *p* divides *m*, or it doesn't (Chapter 7). In the first, *m* ≡ 0 and everything is 0; in the second, *m* and *p* are coprime and Euler applies.
- `Nat.Prime.coprime_iff_not_dvd` says that a prime *p* is coprime to *m* if and only if *p* doesn't divide *m*.
- Euler needs “coprime to *n*”; this Fermat, on the other hand, asks nothing of *m*. The price is working with one prime at a time. Step 6 puts the two primes together.

**Check:** Sage calculated that 61^φ mod *n* = 1220 and 61^(*e*·*d*) mod *n* = 61, but a calculation doesn't say why. Now the reason is proved: modulo 61 both sides are 0, and modulo 53 it's Fermat.

## Step 6 · RSA, for any message

**Aim:** prove that, for different primes *p* and *q* and *e*·*d* = 1 + *k*·(*p* − 1)(*q* − 1), (*m*^*e*)^*d* ≡ *m* (mod *p*·*q*) holds for **every** *m*.

```lean
import Mathlib

theorem fermat (p m t : ℕ) (hp : p.Prime) : m ^ (1 + t * (p - 1)) ≡ m [MOD p] := by
  by_cases h : p ∣ m
  · have h0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
    calc m ^ (1 + t * (p - 1)) ≡ 0 ^ (1 + t * (p - 1)) [MOD p] := h0.pow _
      _ = 0 := by rw [zero_pow (by omega)]
      _ ≡ m [MOD p] := h0.symm
  · have hc : Nat.Coprime m p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    have hf := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hf
    calc m ^ (1 + t * (p - 1)) = m * (m ^ (p - 1)) ^ t := by
          rw [pow_add, pow_one, mul_comm t, pow_mul]
      _ ≡ m * 1 ^ t [MOD p] := (hf.pow t).mul_left m
      _ = m := by rw [one_pow, mul_one]

theorem rsa (p q e d k m : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d = 1 + k * ((p - 1) * (q - 1))) : (m ^ e) ^ d ≡ m [MOD p * q] := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [← pow_mul, hed]
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  constructor
  · have := fermat p m (k * (q - 1)) hp
    convert this using 3
    ring
  · have := fermat q m (k * (p - 1)) hq
    convert this using 3
    ring

example : (61 ^ 17) ^ 2753 ≡ 61 [MOD 61 * 53] :=
  rsa 61 53 17 2753 15 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"The RSA theorem","etiqueta":"project · Chinese remainder theorem · convert","idea":"If two numbers are congruent modulo *p* and modulo *q*, with *p* and *q* coprime, they're congruent modulo *p*·*q*: that's the Chinese remainder theorem. Modulo *p*, the exponent 1 + *k*(*p* − 1)(*q* − 1) is 1 + [*k*(*q* − 1)]·(*p* − 1), and Fermat says that it changes nothing. The same is true modulo *q*.","notas":{"1":"Fermat without exceptions, as in step 5: two cases.","2":"If *p* ∣ *m*: *m* ≡ 0…","3":"…the chain…","4":"…0^(…) = 0…","5":"…with the exponent different from 0 (`omega`).","6":"If *p* ∤ *m*: coprime…","7":"…Euler…","8":"…with φ(*p*) = *p* − 1…","9":"…the chain…","10":"…separate the power…","11":"…and simplify.","12":"RSA. First: two different primes are coprime.","13":"The two powers are joined and *e*·*d* is replaced with 1 + *k*(*p* − 1)(*q* − 1).","14":"By the Chinese remainder theorem, it's enough to prove it modulo *p* and modulo *q*.","15":"Two goals: modulo *p* and modulo *q*.","16":"Modulo *p*: Fermat with *t* = *k*·(*q* − 1).","17":"Fermat's exponent, 1 + *k*(*q* − 1)(*p* − 1), and ours, 1 + *k*((*p* − 1)(*q* − 1)), are the same one written differently: `convert` leaves that equality, without the “1 +” they share…","18":"…and `ring` proves it.","19":"Modulo *q*: Fermat with *t* = *k*·(*p* − 1)…","20":"…the same adjustment…","21":"…and `ring`. RSA is proved.","22":"Sage's 61, as a particular case. Four hypotheses: 61 is prime…","23":"…so is 53…","24":"…61 ≠ 53…","25":"…and 17 · 2753 = 1 + 15 · (60 · 52)."}},"archivo":"datos/trazas/27-rsa-6.json"}
```

- `Nat.modEq_and_modEq_iff_modEq_mul` is the Chinese remainder theorem in the form we need: `m.Coprime n → (a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n])`. With `.mp` you use it from left to right.
- `convert this using 3` compares the goal with what Fermat gives and leaves only the differences as goals: here, the two exponents. `ring` sees that they're equal (it treats *p* − 1 and *q* − 1 as blocks).
- `Nat.coprime_primes` says that two primes are coprime if and only if they're different.
- The theorem asks nothing of *m*: not that it's coprime to *n*, not even that it's less than *n*. What it says is that the **remainder** of *m* modulo *n* comes back. That's why, in Sage, LOCK (22251321, greater than 3233) came back as 1815, the remainder when 22251321 is divided by 3233.

**Check:** the final example is Sage's 61, now as a particular case of a theorem.

::::{div}
:class: afondo
## In depth · Breaking the key

The In depth section of the Sage chapter broke a small key: *n* = 999985999949, *e* = 65537. `factor` split it into 999983 · 1000003, and that was enough to calculate *d* = 83020476125 and read the message SOS (292529), encrypted as 250391786898. Lean can check all those numbers, and something more: that decrypting with that *d* works for any message.

```lean
import Mathlib

example : 999983 * 1000003 = 999985999949 := by norm_num
example : Nat.Prime 999983 := by norm_num
example : Nat.Prime 1000003 := by norm_num

example : 65537 * 83020476125 = 1 + 5441 * ((999983 - 1) * (1000003 - 1)) := by
  norm_num

example : 292529 ^ 65537 % 999985999949 = 250391786898 := by
  decide +kernel
```

```{anywidget} ../widgets/metas.mjs
{"config":{"titulo":"Sage's broken key","etiqueta":"in depth · factoring · decide +kernel","idea":"Anyone who knows the two primes can calculate *d* and decrypt. Lean checks the factorization, that the factors are prime, the relation *e*·*d* = 1 + 5441·(*p* − 1)(*q* − 1) and the encryption of SOS.","notas":{"1":"The factorization that `factor` (PARI) found.","2":"999983 is prime…","3":"…and so is 1000003.","4":"The private key: 65537 · 83020476125 = 1 + 5441 · (999982 · 1000002).","5":"And the encryption of SOS: 292529⁶⁵⁵³⁷ mod 999985999949 = 250391786898. The power has about 360,000 digits, and the kernel calculates it."}},"archivo":"datos/trazas/27-rsa-7.json"}
```

With those numbers, the theorem `rsa` from step 6 is applied with *p* = 999983, *q* = 1000003, *e* = 65537, *d* = 83020476125 and *k* = 5441. It gives (*m*⁶⁵⁵³⁷)^83020476125 ≡ *m* (mod 999985999949) for every *m* (challenge 8). The direct calculation for decrypting, on the other hand, is impossible: the power would have on the order of 10¹² digits. The proof gets to where the calculation can't.

What Lean **doesn't** prove is that RSA is secure. Its security rests on factoring large numbers being hard in practice, and that isn't a theorem: nobody knows how to prove it. It isn't even known whether breaking RSA is as hard as factoring; it's an open question. What Lean guarantees is that the system is **correct**: whoever has the private key always gets the message back.

Rivest, Shamir and Adleman published the method in an MIT technical report in April 1977.
::::

:::{admonition} The same idea in three languages
:class: seealso
Encrypting and decrypting Sage's 65, checked by doing the calculation in the three systems (Lean 4.36.0, Coq 8.18 and Isabelle2026):

```lean
-- Lean
example : 65 ^ 17 % 3233 = 2790 := by decide +kernel
example : 2790 ^ 2753 % 3233 = 65 := by decide +kernel
```

```coq
(* Rocq (Coq) *)
Require Import NArith.
Open Scope N_scope.
Lemma encrypts : 65 ^ 17 mod 3233 = 2790.
Proof. vm_compute. reflexivity. Qed.
Lemma decrypts : 2790 ^ 2753 mod 3233 = 65.
Proof. vm_compute. reflexivity. Qed.
```

```isabelle
(* Isabelle *)
lemma encrypts: "(65::int) ^ 17 mod 3233 = 2790" by eval
lemma decrypts: "(2790::int) ^ 2753 mod 3233 = 65" by eval
```

All three pass the calculation to a calculating machine they trust: Lean's kernel, Coq's virtual machine (`vm_compute`) and the code that Isabelle generates (`eval`). In Coq you use the binary natural numbers `N`: Peano's `nat` writes each number as a chain of successors, and a number with nine thousand digits doesn't fit that way. In Isabelle you use `int`: with `nat`, even 65¹⁷ ran for several minutes without finishing, and with `int` the two calculations take seconds.
:::

## Connections

- The SageMath book (Chapter 26) put together the toy RSA; this project proves why it works.
- Fermat and congruences come from Chapter 15; here they're generalized to Euler.
- The chains of equalities and congruences are the `calc` of Chapter 10, and `by_cases` is the reasoning by cases of Chapter 7.
- `decide +kernel` puts the `decide` of Chapter 23 together with the kernel of Chapter 24.
- `convert` and `ring` (Chapter 14) take care of the differences in writing between what a theorem gives and what you're asked for.

## The end of the book

The book ends with this project. The two projects have done the same thing: taken something that the SageMath book checked with a few cases and proved it for all of them.

One last thing is still missing, and it's only fair to say so: there are questions no machine can close yet, because nobody knows the answer. Whether factoring is really hard is one of them. Lean doesn't guess theorems; it checks the ones that someone is able to prove. What it does guarantee is that what's proved is proved.

## Challenges

1. **Another key.** With *p* = 11 and *q* = 17, prove that φ(187) = 160 and that *e* = 7, *d* = 23 satisfy *e*·*d* = 1 + 1 · 160.

2. **Encrypting and decrypting.** With the key from challenge 1, check that 88 is encrypted as 11 and that 11 is decrypted as 88.

3. **No inverse.** Prove that 3 has no inverse modulo 3120: there is no *d* with 3·*d* ≡ 1 (mod 3120). Why doesn't *e* = 3 work with Sage's key?

4. **The message 3000.** Check that 3000 is encrypted as 1780 and comes back.

5. **Euler fails with 61.** Prove that 61^φ(3233) isn't ≡ 1 (mod 3233).

6. **A message that isn't coprime.** Use the theorem `rsa` to prove that (11⁷)²³ ≡ 11 (mod 11 · 17).

::::{div}
:class: afondo
7. **Signing.** Prove that (*m*^*d*)^*e* ≡ *m* (mod *p*·*q*) too: decrypting and then encrypting returns the message. It's the basis of digital signatures.

8. **Decrypting with the broken key.** Apply `rsa` to the key from the In depth section to prove that (*m*⁶⁵⁵³⁷)^83020476125 ≡ *m* (mod 999983 · 1000003) for every *m*.
::::

## Answers

1. Like `phi_n`:
   ```lean
   example : Nat.totient 187 = 160 := by
     rw [show 187 = 11 * 17 from rfl, Nat.totient_mul (by norm_num),
       Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
   example : 7 * 23 = 1 + 1 * 160 := by norm_num
   ```
2. With small exponents, `norm_num` works: `example : 88 ^ 7 % 187 = 11 := by norm_num` and `example : 11 ^ 23 % 187 = 88 := by norm_num`.
3. If 3·*d* ≡ 1 (mod 3120), then also modulo 3, because 3120 = 3 · 1040; and modulo 3, 3·*d* is 0:
   ```lean
   example : ¬ ∃ d, 3 * d ≡ 1 [MOD 3120] := by
     rintro ⟨d, h⟩
     have h3 : 3 * d ≡ 1 [MOD 3] := Nat.ModEq.of_mul_right 1040 h
     unfold Nat.ModEq at h3
     omega
   ```
   With *e* = 3 there is no *d*: gcd(3, 3120) = 3. Sage gave `ZeroDivisionError` for `inverse_mod(3, 3120)`.
4. `example : 3000 ^ 17 % 3233 = 1780 := by decide +kernel` and `example : 1780 ^ 2753 % 3233 = 3000 := by decide +kernel`.
5. With `phi_n` from step 1:
   ```lean
   example : ¬ 61 ^ Nat.totient 3233 ≡ 1 [MOD 3233] := by
     rw [phi_n]
     decide +kernel
   ```
6. With `fermat` and `rsa` from step 6: `example : (11 ^ 7) ^ 23 ≡ 11 [MOD 11 * 17] := rsa 11 17 7 23 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)`.

::::{div}
:class: afondo
7. It's `rsa` with *e* and *d* swapped; you turn the hypothesis around with `mul_comm`:
   ```lean
   theorem signature (p q e d k m : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
       (hed : e * d = 1 + k * ((p - 1) * (q - 1))) : (m ^ d) ^ e ≡ m [MOD p * q] :=
     rsa p q d e k m hp hq hpq (by rw [mul_comm]; exact hed)
   ```
8. With `rsa` from step 6:
   ```lean
   example (m : ℕ) : (m ^ 65537) ^ 83020476125 ≡ m [MOD 999983 * 1000003] :=
     rsa 999983 1000003 65537 83020476125 5441 m (by norm_num) (by norm_num)
       (by norm_num) (by norm_num)
   ```
::::
