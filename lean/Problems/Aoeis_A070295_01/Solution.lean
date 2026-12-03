import Problems.Aoeis_A070295_01.Statement
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace Problems.Aoeis_A070295_01

private theorem count_eq_difference {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    (n.primesBelow.filter (fun p => ¬ p ∣ n)).card =
      n.primesLE.card - n.primeFactors.card := by
  have hset : n.primesBelow.filter (fun p => ¬ p ∣ n) = n.primesLE \ n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_sdiff,
      Nat.mem_primesLE, Nat.mem_primeFactors]
    by_cases h : p = n
    · subst p
      simp [hc]
    · have hpos : n ≠ 0 := by omega
      have hlt : p < n ↔ p ≤ n := by omega
      simp [hlt, hpos]
      tauto
  rw [hset, Finset.card_sdiff_of_subset]
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hp⟩

private theorem factors_le_log {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

-- Trial division up to 38 suffices for n ≤ 1500, since 39² > 1500.
private def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 37).all (fun i => decide (n = i + 2) || decide (n % (i + 2) ≠ 0))

private lemma primeFlag_iff {n : ℕ} (hn : n ≤ 1500) : primeFlag n = true ↔ n.Prime := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h, hf⟩
    by_contra hc
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hl : n.minFac < 39 := by
      by_contra! ht
      have hh := Nat.pow_le_pow_left ht 2
      omega
    have hmin := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hmod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hmin
    have hcast : n.minFac = i + 2 := by omega
    rcases hf i (by omega) with he | he
    · exact hc (Nat.prime_def_minFac.mpr ⟨h, by omega⟩)
    · apply he
      simpa [← hcast] using hmod
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro i hi
    by_cases h : n % (i + 2) = 0
    · exact Or.inl ((Nat.dvd_prime_two_le hp (by omega : 2 ≤ i + 2)).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inr h

private lemma sieveCount {n : ℕ} (hn : n ≤ 1500) :
    n.primesLE.card = (List.range (n+1)).countP primeFlag := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.primesLE_succ, List.range_succ, List.countP_append, List.countP_singleton]
    have ih' := ih (by omega)
    by_cases hp : (n + 1).Prime
    · have hf := (primeFlag_iff hn).mpr hp
      simp [hp, hf, Nat.notMem_primesLE, ih']
    · have hf : primeFlag (n + 1) = false := Bool.eq_false_iff.mpr (fun h => hp ((primeFlag_iff hn).mp h))
      simp [hp, hf, ih']

private lemma primeCountBase : (1422 : ℕ).primesLE.card = 223 := by
  rw [sieveCount (by decide)]
  decide +kernel

private lemma primesAt1500 : (1500 : ℕ).primesLE.card = 239 := by
  rw [sieveCount (by decide)]
  decide +kernel

private def primeTail : ℕ → ℕ
  | 0 => 0
  | k + 1 => primeTail k + (if primeFlag (1422 + k + 1) then 1 else 0)

private lemma primeCountTail (k : ℕ) (hk : 1422 + k ≤ 1500) :
    (1422 + k).primesLE.card = 223 + primeTail k := by
  induction k with
  | zero => exact primeCountBase
  | succ k ih =>
    change (1422 + k + 1).primesLE.card = 223 + primeTail (k + 1)
    rw [Nat.primesLE_succ, primeTail]
    have ih' := ih (by omega)
    by_cases hp : (1422 + k + 1).Prime
    · have hf : primeFlag (1422 + k + 1) = true := (primeFlag_iff hk).mpr hp
      rw [if_pos hp, Finset.card_insert_of_notMem (Nat.notMem_primesLE _), ih', if_pos hf]
      omega
    · have hf : primeFlag (1422 + k + 1) = false :=
        Bool.eq_false_iff.mpr (fun h => hp ((primeFlag_iff hk).mp h))
      simp [hp, hf, ih']

private lemma checkTail : ∀ j : Fin 78, let n := 1422 + j.val
    primeFlag n = false → 223 + primeTail j.val - n.primeFactors.card ≠ 223 := by decide +kernel

private lemma smallRange {n : ℕ} (hn : n < 1500) (hn2 : 2 ≤ n) (hc : ¬ n.Prime) :
    n.primesLE.card - n.primeFactors.card ≠ 223 := by
  by_cases h : n ≤ 1422
  · have h₁ := Finset.card_le_card (Nat.primesLE_mono h)
    rw [primeCountBase] at h₁
    have h₂ := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < n))
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1422 ≤ n)
    rw [primeCountTail k (by omega)]
    exact checkTail ⟨k, by omega⟩ (Bool.eq_false_iff.mpr fun h => hc ((primeFlag_iff (by omega)).mp h))

-- Halving n changes its binary logarithm by one, and loses at least one prime.
private theorem manyPrimes {n : ℕ} (hn : 1500 ≤ n) : 224 + Nat.log 2 n ≤ n.primesLE.card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 3000
    · have hlog : Nat.log 2 n < 12 := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hcard := Finset.card_le_card (Nat.primesLE_mono hn)
      rw [primesAt1500] at hcard
      omega
    · have ih' := ih (n / 2) (by omega) (by omega)
      obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hcard : (n / 2).primesLE.card < n.primesLE.card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset (Nat.primesLE_mono (show n / 2 ≤ n by omega))).2
        exact ⟨p, Nat.mem_primesLE.mpr ⟨by omega, hp⟩,
          fun hm => (Nat.not_le_of_gt hlo) (Nat.le_of_mem_primesLE hm)⟩
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ n by omega)]
      omega

theorem solution : statement := by
  intro n hn hc
  rw [count_eq_difference hn hc]
  by_cases h : n < 1500
  · exact smallRange h hn hc
  · have hprimes := manyPrimes (n := n) (by omega)
    have hfactors := factors_le_log (n := n) (by omega)
    omega

end Problems.Aoeis_A070295_01
