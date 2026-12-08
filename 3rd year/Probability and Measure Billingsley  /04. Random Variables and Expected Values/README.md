# Chapter 4. Random Variables and Expected Values

Selected results from Patrick Billingsley, *Probability and Measure*, third
edition, Chapter 4, printed pp. 254–326.

| Section | Lean coverage |
| --- | --- |
| §20. Random variables and distributions | Generated events, measurable factorization, prescribed laws, independence of row vectors and of two disjoint groups, the joint-law and section formulas, and the subsequence criterion for convergence in probability. The empirical CDF converges at each fixed threshold, and almost surely at all rational thresholds simultaneously. |
| §21. Expected values | Expectation from the law, convolution and factorization for independent variables, indicator expectations, Jensen, Markov and Chebyshev inequalities, variance identities, and factorization of moment-generating functions. |
| §22. Sums of independent random variables | Strong law, tail zero–one law, variance additivity, and a Chebyshev bound for the terminal sum. A related uniqueness result uses equality of the entire complex moment-generating function. |
| §23. The Poisson process | Exponential CDF and survival law, exponential memorylessness, Poisson masses and addition, and the binomial-to-Poisson limit with a common success probability within each row. |
| §24. The ergodic theorem | Preservation of expectation under iteration and the maximal ergodic inequality (Theorem 24.2). |

The full uniform Glivenko–Cantelli theorem (20.6), Laplace-tail uniqueness (22.2),
the maximal inequalities and random-series criteria in §22, the heterogeneous
Poisson limit and process characterizations in §23, and the pointwise ergodic
theorem (24.1) remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. Run
`lake env lean /path/to/BillingsleyChapter04.lean` from that Mathlib checkout.
