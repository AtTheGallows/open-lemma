import Problems.A2606_12880_02.StripSearch
import Problems.A2606_12880_02.PlaneLines

namespace Problems.A2606_12880_02.Plane

def Strip (r : Nat → Nat) (n : Nat) : Prop :=
  (∀ i, r i < 64) ∧ (∀ i < n, 2 ≤ weight (r i)) ∧
  ∀ t, t+5 < n → window (r t) (r (t+1)) (r (t+2)) (r (t+3)) (r (t+4)) (r (t+5))

def score (r : Nat → Nat) : Nat → Int
  | 0 => 0
  | j+1 => score r j + 15 - 7 * (weight (r j) : Int)

private lemma fits {r n} (h : Strip r n) (j) (hj : j < n) :
    r j &&& need (past r j) = need (past r j) := by
  by_cases hj' : j < 5
  · have hj5 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hj5 with rfl|rfl|rfl|rfl|rfl <;> simp [past,need]
  · obtain ⟨t,rfl⟩ : ∃ t, j=t+5 := ⟨j-5,by omega⟩
    apply align
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl <;> apply h.1
    · exact h.2.2 t hj

private lemma follow {r n} (h : Strip r n)
    (pos : ∀ k, 0 < k → k ≤ n → 0 < score r k)
    (j c fuel : Nat) (hj : j ≤ n) (eq : (c:Int) = score r j)
    (ok : excursion (past r j) c fuel = true) : score r n ≤ 10 := by
  induction fuel generalizing j c with
  | zero => simp [excursion] at ok
  | succ f ih =>
    simp only [excursion] at ok
    split at ok
    · contradiction
    rename_i hc
    by_cases done : j = n
    · subst j; omega
    have ltj : j < n := by omega
    have good := fits h j ltj
    have hp := pos (j+1) (by omega) (by omega)
    have hs : score r (j+1) = score r j + 15 - 7*(weight (r j):Int) := rfl
    have low := h.2.1 j ltj
    have wh : weight (r j) = 2 ∨ weight (r j) = 3 := by omega
    have mem := lookup ⟨r j,h.1 j⟩
    rcases Bool.and_eq_true_iff.mp ok with ⟨hl,hh⟩
    rcases wh with a|a
    · have z := List.all_eq_true.mp hl (r j) (mem.1.mp a)
      simp [good] at z
      exact ih (j+1) (c+1) (by omega) (by omega) z
    · have hc6 : ¬ c ≤ 6 := by omega
      simp [hc6] at hh
      have z := hh (r j) (mem.2.mp a)
      simp [good] at z
      exact ih (j+1) (c-6) (by omega) (by omega) z

private theorem positiveBound {r n} (h : Strip r n)
    (pos : ∀ k, 0 < k → k ≤ n → 0 < score r k)
    (root : seedSafe 0 0 [] 6 = true) : score r n ≤ 10 := by
  have up (j : Nat) (hj : j ≤ n) : score r j ≤ (j:Int) := by
    induction j with
    | zero => simp [score]
    | succ j ih =>
      have := ih (by omega); have := h.2.1 j (by omega)
      simp only [score]; omega
  by_cases short : n < 6
  · have := up n le_rfl; omega
  have six (j : Nat) (hj : j < 6) : weight (r j) = 2 := by
    have := up j (by omega); have := pos (j+1) (by omega) (by omega)
    have := h.2.1 j (by omega)
    simp only [score] at *; omega
  have vert (x : Fin 6) : 2 ≤ count r x 6 := by
    have := (h.2.2 0 (by omega)).1 x
    simpa [count,Nat.add_assoc] using this
  have cap := firstCap r (fun i => six _ i.isLt) vert
  have clean := noTriple r (fun j _ => h.1 j) cap
  have start (j : Nat) (hj : j ≤ 6) :
      seedSafe (memory r j).1 (memory r j).2 (past r j) (6-j) = true := by
    induction j with
    | zero => exact root
    | succ j ih =>
      have prev := ih (by omega)
      have e : 6-j=(6-(j+1))+1 := by omega
      rw [e,seedSafe] at prev
      have cand := List.all_eq_true.mp prev (r j) ((lookup ⟨r j,h.1 j⟩).1.mp (six j (by omega)))
      simpa [memory,past,fits h j (by omega),clean j (by omega)] using cand
  have sc (j : Nat) (hj : j ≤ 6) : score r j = (j:Int) := by
    induction j with
    | zero => rfl
    | succ j ih => simp [score,ih (by omega),six j (by omega)]; omega
  exact follow h pos 6 6 32 (by omega) (sc 6 le_rfl).symm (start 6 le_rfl)

private lemma scoreShift (r : Nat → Nat) (j k : Nat) :
    score r (j+k) = score r j + score (fun i => r (j+i)) k := by
  induction k with
  | zero => simp [score]
  | succ k ih => rw [Nat.add_succ]; simp only [score,ih]; omega

theorem stripBound (root : seedSafe 0 0 [] 6 = true) (n : Nat) (r : Nat → Nat)
    (h : Strip r n) : score r n ≤ 10 := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases pos : ∀ k, 0 < k → k ≤ n → 0 < score r k
    · exact positiveBound h pos root
    push Not at pos
    obtain ⟨k,hk,kn,low⟩ := pos
    have valid : Strip (fun i => r (k+i)) (n-k) := by
      refine ⟨fun i => h.1 _,fun i hi => h.2.1 _ (by omega),?_⟩
      intro t ht
      simpa [Nat.add_assoc] using h.2.2 (k+t) (by omega)
    have := ih (n-k) (by omega) _ valid
    have add := scoreShift r k (n-k)
    rw [Nat.add_sub_of_le kn] at add
    omega

theorem holeBound (root : seedSafe 0 0 [] 6 = true) (n : Nat) (r : Nat → Nat)
    (h : Strip r n) : 15*n ≤ 7*(∑ i ∈ Finset.range n, weight (r i)) + 10 := by
  have eq (k : Nat) : score r k = 15*(k:Int) - 7*(∑ i ∈ Finset.range k, (weight (r i):Int)) := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [score,ih,Finset.sum_range_succ]; push_cast; omega
  have ub := stripBound root n r h
  rw [eq] at ub
  exact_mod_cast (show 15*(n:Int) ≤ 7*(∑ i ∈ Finset.range n, (weight (r i):Int)) + 10 by omega)

def stripPeriod (i : Fin 42) : Nat := ![6,48,38,24,3,9,36,48,6,25,3,24,36,33,6,24,35,24,6,33,36,24,3,25,6,48,36,9,3,24,38,48,6,9,33,24,6,49,6,24,33,9] i

def exactStripPeriod : Prop :=
    (∑ i : Fin 42, weight (stripPeriod i)) = 90 ∧ ∀ i : Fin 42,
      stripPeriod i < 64 ∧ 2 ≤ weight (stripPeriod i) ∧
      window (stripPeriod i) (stripPeriod (i+1)) (stripPeriod (i+2))
        (stripPeriod (i+3)) (stripPeriod (i+4)) (stripPeriod (i+5))


theorem stripAttained : exactStripPeriod := by unfold exactStripPeriod window; decide +kernel

end Problems.A2606_12880_02.Plane
