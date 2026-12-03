import Problems.A2606_12880_02.PlaneSearch

namespace Problems.A2606_12880_02.Plane

/-- A positive-score excursion gains one on a two-hole row and loses six
on a three-hole row. Larger rows always end an excursion of score at most ten. -/
def excursion (rows : List Nat) (credit : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    if credit > 10 then false else
    let mask := need rows
    let allowed := fun m => m &&& mask != mask
    (light.all fun m => allowed m || excursion (m::rows) (credit+1) fuel) &&
    (decide (credit ≤ 6) ||
     heavy.all fun m => allowed m || excursion (m::rows) (credit-6) fuel)

def seedSafe (seen twice : Nat) (rows : List Nat) : Nat → Bool
  | 0 => excursion rows 6 32
  | n+1 =>
    let mask := need rows
    light.all fun m => (m &&& mask != mask || m &&& twice != 0) ||
      seedSafe (seen ||| m) (twice ||| (seen &&& m)) (m::rows) n

def pairMask (i : Fin 15) : Nat := light.getD i.val 0
end Problems.A2606_12880_02.Plane
