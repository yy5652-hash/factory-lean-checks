# Lean 4 checks for selected number-theory results

Lean 4 / Mathlib (`v4.36.0`) formalizations of **parts** of three results from Zenodo records by Yi Yu (New York University). None of these files formalizes the full paper; each one says in its header exactly what is proved.

| File | What is proved in Lean | Axioms | Paper |
|---|---|---|---|
| `McCranieTwoPrimes.lean` | **For distinct primes p, q, a, b ≥ 1, max(a,b) ≥ 3: p^a q^b is k-hyperperfect iff (up to swapping) b = 1, k = p − 1, q = p^(a+1) − p + 1.** Also: a, b ≥ 2 forces a = b = 2. The odd-k corollary is not formalized. | standard (`propext`, `Classical.choice`, `Quot.sound`) | [10.5281/zenodo.24775260](https://doi.org/10.5281/zenodo.24775260), [10.5281/zenodo.24804111](https://doi.org/10.5281/zenodo.24804111) |
| `Erdos828Converse.lean` | **Converse direction** of the classification of φ(n) ∣ n + a (Erdős Problem 828), with no size hypothesis. The forward direction is not formalized. | standard | [10.5281/zenodo.24706237](https://doi.org/10.5281/zenodo.24706237) |
| `A256544Finite.lean` | Finite check: every n ≤ 1000 is a sum of three values ⌊T(x)/m⌋ for m ∈ {1,2,3,5,7,13,15,21,9,18,27,45,63,25}. The general statement is not formalized. | uses `native_decide` | [10.5281/zenodo.24806380](https://doi.org/10.5281/zenodo.24806380), [10.5281/zenodo.24809661](https://doi.org/10.5281/zenodo.24809661) |

## Rerun

```bash
lake exe cache get
lake build
lake env lean FactoryVerify/McCranieTwoPrimes.lean   # prints the axioms used
```

GitHub Actions runs the same build on every push and fails on any `sorry`.
