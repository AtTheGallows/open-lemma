import Mathlib

/-!
# Example of a published statement (not a real problem)

This folder shows what a problem in the queue looks like before anyone solves it: the statement,
a second formalization written without looking at the first, a proof that the two agree, and
`audit.json`. A submission adds `Solution.lean` and `problem.json` and changes nothing else.
-/

namespace Problems.A0000_00000_01

/-- **Example.** Original text: "The sum of the first $n$ odd numbers is $n^2$."

Modelling choices: the first `n` odd numbers are `2 * i + 1` for `i < n`. -/
def statement : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2

end Problems.A0000_00000_01
