import Mathlib.NumberTheory.PrimeCounting

namespace Problems.Aoeis_A070295_01

/-- Sean A. Irvine, OEIS A070295 (7 June 2024): "Conjecture: a(223) = 0."

A070295(k) is the least composite with exactly k smaller primes that do not
divide it, with value zero if no such composite exists. We express that zero
case directly. The bound is strict and the count is of distinct primes.
Source: https://oeis.org/A070295 -/
def statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
    (n.primesBelow.filter (fun p => ¬ p ∣ n)).card ≠ 223

end Problems.Aoeis_A070295_01
