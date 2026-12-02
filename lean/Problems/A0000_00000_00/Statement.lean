/-!
# Example problem (not a real one)

This folder shows the layout every submission follows. It is not in the catalog.
-/

namespace Problems.A0000_00000_00

/-- **Example.** Original text: "For every natural number $n$, $n + 0 = n$."

Modelling choices: natural numbers are `Nat`, addition is `Nat.add`. -/
def statement : Prop :=
  ∀ n : Nat, n + 0 = n

end Problems.A0000_00000_00
