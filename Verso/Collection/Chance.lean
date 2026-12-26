set_option doc.verso true

/-!
# Probability

Write the sample space before assigning weights. Test a conditioning formula on a two by two table and identify the denominator.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/01.%20Probability%20and%20Counting/BlitzsteinHwangChapter01.lean) · {lit}`Legacy.Chance.Unit273`

Read {lit}`multiplication_rule` then {lit}`multiplication_rule_constant` then {lit}`birthday_collision_certain_of_more_people`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/02.%20Conditional%20Probability/BlitzsteinHwangChapter02.lean) · {lit}`Legacy.Chance.Unit274`

Read {lit}`conditional_ratio` then {lit}`conditioned_is_probability` then {lit}`independent_given_event_iff`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/03.%20Random%20Variables%20and%20Their%20Distributions/BlitzsteinHwangChapter03.lean) · {lit}`Legacy.Chance.Unit275`

Read {lit}`law` then {lit}`law_probability` then {lit}`cdf_determines_law`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/04.%20Expectation/BlitzsteinHwangChapter04.lean) · {lit}`Legacy.Chance.Unit276`

Read {lit}`expectation_add` then {lit}`expectation_scale` then {lit}`binomial_poisson_limit`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/05.%20Continuous%20Random%20Variables/BlitzsteinHwangChapter05.lean) · {lit}`Legacy.Chance.Unit277`

Read {lit}`density_normalization` then {lit}`density_event` then {lit}`poisson_first_wait_survival`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/06.%20Moments/BlitzsteinHwangChapter06.lean) · {lit}`Legacy.Chance.Unit278`

Read {lit}`rawMoment` then {lit}`centralMoment` then {lit}`bernoulli_pgf`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/07.%20Joint%20Distributions/BlitzsteinHwangChapter07.lean) · {lit}`Legacy.Chance.Unit279`

Read {lit}`jointLaw` then {lit}`jointCDF` then {lit}`poisson_split_mass_ratio`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/08.%20Transformations/BlitzsteinHwangChapter08.lean) · {lit}`Legacy.Chance.Unit280`

Read {lit}`transform_density_one_dim` then {lit}`transform_density_jacobian` then {lit}`independent_min_survival`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/09.%20Conditional%20Expectation/BlitzsteinHwangChapter09.lean) · {lit}`Legacy.Chance.Unit281`

Read {lit}`eventExpectation` then {lit}`eventExpectation_eq` then {lit}`totalVariance`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/10.%20Inequalities%20and%20Limit%20Theorems/BlitzsteinHwangChapter10.lean) · {lit}`Legacy.Chance.Unit282`

Read {lit}`cauchySchwarz` then {lit}`jensen` then {lit}`studentTLaw_symmetric`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/11.%20Markov%20Chains/BlitzsteinHwangChapter11.lean) · {lit}`Legacy.Chance.Unit283`

Read {lit}`TransitionMatrix` then {lit}`IsDistribution` then {lit}`weatherMatrix_stationary`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/2nd%20year/Introduction%20to%20Probability%20Blitzstein/12.%20Markov%20Chain%20Monte%20Carlo/BlitzsteinHwangChapter12.lean) · {lit}`Legacy.Chance.Unit284`

Read {lit}`accepted` then {lit}`metropolisHastings` then {lit}`randomScan_acceptance_eq_one`.
-/
