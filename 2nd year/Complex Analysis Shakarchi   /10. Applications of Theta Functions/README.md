# Chapter 10 · Applications of Theta Functions

Selected results from Chapter 10 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi, formalized in Lean 4.

| Source | Lean coverage |
| --- | --- |
| §1 | Theta convergence and holomorphicity, periods and lattice zeros, Jacobi's triple-product identity, the theta constant product and nonvanishing, theta inversion, and Dedekind eta inversion with the chapter's branch |
| §2 | Euler's pentagonal number theorem on the unit disc and the partition generating product as a formal power series |
| §3 | Theta-power generating series for signed ordered square representations, the two-square representability criterion, four-square existence, reversal of the weight-two Eisenstein sum, and inversion for the chapter's modified weight-two series |

The complete description and multiplicities of the theta zeros, complex evaluation of the partition generating product, the exact two-square and four-square representation counts, and the remaining cusp estimates, exercises and problems are outside this formalization. Four-square existence uses Mathlib's arithmetic proof.

`AnalyticTripleProduct.lean` adapts the Apache-licensed proof from [An Invitation to q-Series in Lean](https://github.com/xiangyazi24/invitation-to-qseries-lean), commit `e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10`. It combines the three required upstream modules with import and proof-syntax updates. See `LICENSE-QSeries`.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. Set `chapter` to the absolute path of this directory. From the Mathlib checkout, run the following.

```sh
chapter=/absolute/path/to/chapter
build=$(mktemp -d)
lake env lean --root="$chapter" -o "$build/AnalyticTripleProduct.olean" "$chapter/AnalyticTripleProduct.lean"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2"' _ "$build" "$chapter/SteinShakarchiChapter10.lean"
```
