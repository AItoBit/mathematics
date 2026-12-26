set_option doc.verso true

/-!
# Operations Research

Write a feasible plan and a dual bound. Equality of the two objectives can certify optimality without enumerating all plans.

Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.

## Unit 1

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/01.%20Introduction/HillierChapter01.lean) · {lit}`Legacy.OperationsResearch.Unit315`

Read {lit}`IsOptimal` then {lit}`finite_optimum_exists` then {lit}`express_optimal_at_nine`.

## Unit 2

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/02.%20Overview%20of%20the%20Operations%20Research%20Modeling%20Approach/HillierChapter02.lean) · {lit}`Legacy.OperationsResearch.Unit316`

Read {lit}`Model` then {lit}`Model.Feasible` then {lit}`production_example_optimal`.

## Unit 3

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/03.%20Introduction%20to%20Linear%20Programming/HillierChapter03.lean) · {lit}`Legacy.OperationsResearch.Unit317`

Read {lit}`LinearProgram` then {lit}`LinearProgram.Feasible` then {lit}`crop_allocation_optimal`.

## Unit 4

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/04.%20Solving%20Linear%20Programming%20Problems%20The%20Simplex%20Method/HillierChapter04.lean) · {lit}`Legacy.OperationsResearch.Unit318`

Read {lit}`slack_equivalence` then {lit}`minimum_ratio_step` then {lit}`wyndor_final_solution`.

## Unit 5

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/05.%20The%20Theory%20of%20the%20Simplex%20Method/HillierChapter05.lean) · {lit}`Legacy.OperationsResearch.Unit319`

Read {lit}`unique_optimum_not_strict_mixture` then {lit}`basic_dictionary` then {lit}`wyndor_revised_update`.

## Unit 6

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/06.%20Duality%20Theory%20and%20Sensitivity%20Analysis/HillierChapter06.lean) · {lit}`Legacy.OperationsResearch.Unit320`

Read {lit}`PrimalFeasible` then {lit}`DualFeasible` then {lit}`wyndor_primal_dual_certificate`.

## Unit 7

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/07.%20Other%20Algorithms%20for%20Linear%20Programming/HillierChapter07.lean) · {lit}`Legacy.OperationsResearch.Unit321`

Read {lit}`dual_simplex_ratio_step` then {lit}`nonnegative_row_infeasible` then {lit}`wyndor_dual_tableau_pivots`.

## Unit 8

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/08.%20The%20Transportation%20and%20Assignment%20Problems/HillierChapter08.lean) · {lit}`Legacy.OperationsResearch.Unit322`

Read {lit}`Feasible` then {lit}`cost` then {lit}`job_shop_optimal`.

## Unit 9

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/09.%20Network%20Optimization%20Models/HillierChapter09.lean) · {lit}`Legacy.OperationsResearch.Unit323`

Read {lit}`Walk` then {lit}`potential_le_walk_cost` then {lit}`distribution_minimum_cost`.

## Unit 10

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/10.%20Dynamic%20Programming/HillierChapter10.lean) · {lit}`Legacy.OperationsResearch.Unit324`

Read {lit}`Trajectory` then {lit}`bellman_lower_bound` then {lit}`vegas_optimal_first_bet`.

## Unit 11

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/11.%20Integer%20Programming/HillierChapter11.lean) · {lit}`Legacy.OperationsResearch.Unit325`

Read {lit}`bit` then {lit}`contingent_iff` then {lit}`california_warehouse_cut`.

## Unit 12

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/12.%20Nonlinear%20Programming/HillierChapter12.lean) · {lit}`Legacy.OperationsResearch.Unit326`

Read {lit}`wyndorFeasible` then {lit}`boundaryObjective` then {lit}`quadratic_optimum`.

## Unit 13

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/13.%20Metaheuristics/HillierChapter13.lean) · {lit}`Legacy.OperationsResearch.Unit327`

Read {lit}`bestSoFar` then {lit}`bestSoFar_append` then {lit}`continuous_fitness_optimum`.

## Unit 14

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/14.%20Game%20Theory/HillierChapter14.lean) · {lit}`Legacy.OperationsResearch.Unit328`

Read {lit}`IsSaddle` then {lit}`campaignOne` then {lit}`game_lp_weak_duality`.

## Unit 15

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/15.%20Decision%20Analysis/HillierChapter15.lean) · {lit}`Legacy.OperationsResearch.Unit329`

Read {lit}`perfect_information_bound` then {lit}`findingProbability` then {lit}`utility_policy_optimum`.

## Unit 16

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/16.%20Markov%20Chains/HillierChapter16.lean) · {lit}`Legacy.OperationsResearch.Unit330`

Read {lit}`IsStochastic` then {lit}`compose` then {lit}`repair_stationary_unique`.

## Unit 17

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/17.%20Queueing%20Theory/HillierChapter17.lean) · {lit}`Legacy.OperationsResearch.Unit331`

Read {lit}`occupancy` then {lit}`occupancy_nonneg` then {lit}`deterministic_service_halves_queue`.

## Unit 18

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/18.%20Inventory%20Theory/HillierChapter18.lean) · {lit}`Legacy.OperationsResearch.Unit332`

Read {lit}`eoqCost` then {lit}`eoq` then {lit}`bicycle_profit_optimum`.

## Unit 19

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/19.%20Markov%20Decision%20Processes/HillierChapter19.lean) · {lit}`Legacy.OperationsResearch.Unit333`

Read {lit}`continuation` then {lit}`discountedStep` then {lit}`machine_average_optimum`.

## Unit 20

[Lean source](https://github.com/AItoBit/mathematics/blob/18864285e68a6fa27bd9a294659cf79518f14324/3rd%20year/Introduction%20to%20Operations%20Research/20.%20Simulation/HillierChapter20.lean) · {lit}`Legacy.OperationsResearch.Unit334`

Read {lit}`congruential` then {lit}`congruential_in_range` then {lit}`table20_1_fixed_trace`.
-/
