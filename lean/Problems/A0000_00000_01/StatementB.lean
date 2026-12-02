import Mathlib

namespace Problems.A0000_00000_01.B

/-- **Example, second formalization.** Original text: "The sum of the first $n$ odd numbers is $n^2$."

Modelling choices: the first `n` odd numbers are `2 * k - 1` for `1 ≤ k ≤ n`, written over `ℤ`
so that the subtraction is the usual one. -/
def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) = (n : ℤ) ^ 2

end Problems.A0000_00000_01.B
