import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.BigOperators

namespace Problems.Aoeis_A211898_01

/-- The integer base of the weight of a cycle of length `k`. -/
def base (k : ℕ) : ℤ := 2 ^ k - (-1) ^ k

/-- Coefficients of Hanna's ordinary generating function
`A(x) = exp(∑_{k≥1} base(k)^k x^k / k)`. Comparing coefficients in
`A'(x) = A(x) * (log A(x))'` gives the recurrence, with constant term 1. -/
def coefficient : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (∑ i : Fin (n + 1),
      (base (i.val + 1) : ℚ) ^ (i.val + 1) * coefficient (n - i.val)) / (n + 1)
termination_by n => n

/-- Paul D. Hanna, OEIS A211898 (25 April 2012), equivalent formulation in the entry:
"n!*a(n)/3^n is an integer not divisible by 3 for n>=0."
We take the defining coefficients over the rationals and require an integer
witness to the stated normalisation for every index, starting at zero.
Source: https://oeis.org/A211898 -/
def statement : Prop :=
  ∀ n : ℕ, ∃ b : ℤ, ¬ (3 : ℤ) ∣ b ∧
    (n.factorial : ℚ) * coefficient n / 3 ^ n = b

end Problems.Aoeis_A211898_01
