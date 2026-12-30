# Lean 4 check of some steps

Lean 4.37.1, without Mathlib. The code does **not** prove Theorem 1.1 of the paper. It checks the steps below, over an arbitrary totally ordered commutative ring given by the class `OrderedCommRing`. No `sorry`; at most the axioms `propext`, `Classical.choice` and `Quot.sound`. All theorems are in [`ElasticWire/ReversalCore.lean`](ElasticWire/ReversalCore.lean).

| Paper | Theorem |
|---|---|
| Lemma 3.1(2), values at the ends | `reversal_endpoint_conservation` |
| Proposition 4.6, last step, finitely many excursions | `dimple_dichotomy_lower_bound` |
| Section 5, q₁ = q₂ | `equal_arcs_of_closure` |
| Section 5, turning number 0 | `zero_winding_of_equal_arcs` |
| (5.1) and 31.6·0.1143^(1/3) > 15.33378, as integer inequalities | `nbhd_*` |
| Section 5, final logical step | `strict_double_reversal_assembly` |

In the last theorem the analytic facts, such as e₁(d) > 2A, are hypotheses. The theorems `hjb_*` and `s_curve_below_N2_reversals` are not used in the paper.

## Not formalised

The existence of minimisers, the variational equations, the elliptic-function formulas, the rest of Sections 3 and 4, the interval certificates (I1)–(I5), and the bounds for π.

## Build

    lake build
