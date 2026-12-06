# Chapter 8 — Euclidean Domains, Principal Ideal Domains and Unique Factorization Domains

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 8.1 | Minimal ideal generators, greatest common divisors, associated generators, the extended Euclidean identity, and universal side divisors |
| 8.2 | Bézout identities, nonzero prime ideals in PIDs, the polynomial PID field criterion, and the principal ideal property from a Dedekind–Hasse norm |
| 8.3 | Prime and irreducible elements, factorization existence and uniqueness, gcd via minimum prime exponents, a multiplicative Dedekind–Hasse norm for PIDs, and unique factorization of integers |
| Applications in 8.3 | The square root of minus one modulo a prime, rational primes in the Gaussian integers, and the prime and general sums-of-two-squares criteria using natural-number squares |

The uniqueness of a prime's representation as a sum of two squares up to sign and order, the full Gaussian irreducible classification, worked examples, and exercises remain outside the module. The residue-field criterion uses the equivalent condition that a prime is not congruent to three modulo four.

The module contains 25 theorems. Run `lake env lean /path/to/DummitFooteChapter08.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
