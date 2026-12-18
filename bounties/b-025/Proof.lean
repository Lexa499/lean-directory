import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, hs, ↓reduceIte, removeLiq]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self, hr0]
      simp only [Nat.zero_add]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self, hr1]
      simp only [Nat.zero_add]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · -- Non-empty pool: minted shares are min-proportional.
    have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a0 * p.shares / p.r0 := Nat.min_le_left _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a1 * p.shares / p.r1 := Nat.min_le_right _ _
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤ a0 * p.shares := by
      by_cases hr0 : p.r0 = 0
      · rw [hr0] at hm0 ⊢
        simp only [Nat.div_zero, Nat.le_zero] at hm0
        simp [hm0]
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr0)).mp hm0
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤ a1 * p.shares := by
      by_cases hr1 : p.r1 = 0
      · rw [hr1] at hm1 ⊢
        simp only [Nat.div_zero, Nat.le_zero] at hm1
        simp [hm1]
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr1)).mp hm1
    simp only [addLiq, hs, ↓reduceIte, removeLiq]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    rw [hm] at key0 key1
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0, Nat.mul_comm m a0]
      exact Nat.add_le_add key0 (Nat.le_refl _)
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1, Nat.mul_comm m a1]
      exact Nat.add_le_add key1 (Nat.le_refl _)
