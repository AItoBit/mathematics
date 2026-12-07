# Chapter 8 · Conformal Mappings

Lean 4 formalization of selected results from Chapter 8 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Source | Lean coverage |
| --- | --- |
| §1 | Injective holomorphic maps have nonzero derivative and holomorphic inverse on their range. Explicit Cayley equivalence and preservation of harmonicity under holomorphic precomposition |
| §2 | All three parts of Schwarz's lemma, disc automorphism classification, and the construction of upper-half-plane automorphisms from real determinant-one matrices |
| §3 | Existence and uniqueness in the normalized Riemann mapping theorem, the equivalence of proper simply connected domains, Montel's theorem, compact exhaustion, and the injective-or-constant limit theorem |
| §4 | Holomorphicity and nonvanishing of the Schwarz–Christoffel integrand on the upper half-plane and existence of local primitives |

The converse upper-half-plane automorphism classification, polygonal boundary extension, the full Schwarz–Christoffel mapping theorem, and the exercises and problems remain outside this formalization.

The Riemann mapping existence proof in `SS08RiemannMapping.lean` adapts Yury Kudryashov's [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505) at commit `d43061d911b1aeae0788591da437a3b115098962`. The adaptation updates the APIs for the pinned Mathlib revision and includes the required unit-disc shift lemmas under the accompanying Apache 2.0 license.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. Set `chapter` to the absolute path of this directory, then run from the Mathlib checkout.

```sh
chapter=/absolute/path/to/chapter
build=$(mktemp -d)
lake env lean --root="$chapter" -o "$build/SS08RiemannMapping.olean" "$chapter/SS08RiemannMapping.lean"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2"' _ "$build" "$chapter/SteinShakarchiChapter08.lean"
```
