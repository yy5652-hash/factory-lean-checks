# Lean 4 checks for selected number-theory results

Lean 4 / Mathlib (`v4.36.0`) formalizations of results (in full or in part) from five from Zenodo records by Yi Yu (New York University). Each file says in its header exactly what is proved; only `McCranieOddK.lean` formalizes its paper's main theorem in full.

| File | What is proved in Lean | Axioms | Paper |
|---|---|---|---|
| `McCranieOddK.lean` | **Full main theorem: for odd k > 1, if n is k-hyperperfect and ω(n) ≤ 2 or Ω(n) ≤ 4, then n = p²q with p ≠ q primes, 2p = 3k + 1, q = 3k + 4.** Also the two-prime characterization (max(a,b) ≥ 3: b = 1, k = p − 1, q = p^(a+1) − p + 1) and a, b ≥ 2 ⇒ a = b = 2. | standard (`propext`, `Classical.choice`, `Quot.sound`) | [10.5281/zenodo.24775260](https://doi.org/10.5281/zenodo.24775260), [10.5281/zenodo.24804111](https://doi.org/10.5281/zenodo.24804111) |
| `Erdos828Converse.lean` | **Converse direction** of the classification of φ(n) ∣ n + a (Erdős Problem 828), with no size hypothesis. The forward direction is not formalized. | standard | [10.5281/zenodo.24706237](https://doi.org/10.5281/zenodo.24706237) |
| `A256544Finite.lean` | Finite check: every n ≤ 1000 is a sum of three values ⌊T(x)/m⌋ for m ∈ {1,2,3,5,7,13,15,21,9,18,27,45,63,25}. The general statement is not formalized. | uses `native_decide` | [10.5281/zenodo.24806380](https://doi.org/10.5281/zenodo.24806380), [10.5281/zenodo.24809661](https://doi.org/10.5281/zenodo.24809661) |
| `A079727C1Public.lean` | Finite check: a(p²) ≡ 8 + p² (mod p³), a(N) = Σ_{k≤N} C(2k,k)³, for every prime p < 60 with p ≡ 3, 5, 6 (mod 7). | uses `native_decide` | [10.5281/zenodo.24771175](https://doi.org/10.5281/zenodo.24771175) |
| `A179524VanishPublic.lean` | Finite check: Σ_{n<p} a(n) ≡ 0 (mod p²) for every prime p < 200 with p ≡ 11, 13, 17, 19 (mod 20). | uses `native_decide` | [10.5281/zenodo.24809382](https://doi.org/10.5281/zenodo.24809382) |

## Rerun

```bash
lake exe cache get
lake build
lake env lean FactoryVerify/McCranieOddK.lean   # prints the axioms used
```

GitHub Actions runs the same build on every push and fails on any `sorry`.
