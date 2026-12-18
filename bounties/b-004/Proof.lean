import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

/-- One successful use either resets the period (strictly advancing
`lastReset`) or draws exactly `useAmount` from the remaining allowance
without touching `lastReset`. -/
private theorem spendingLimitUse_cases
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    (sl.lastReset < sl'.lastReset) ∨
    (sl'.lastReset = sl.lastReset ∧ useAmount ≤ sl.remainingAmount ∧
      sl'.remainingAmount = sl.remainingAmount - useAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      left
      simp only
      have hperiods : 1 ≤ (now - sl.lastReset) / sl.periodSeconds := by
        rw [Nat.le_div_iff_mul_le hc.1]
        omega
      have : 1 * sl.periodSeconds ≤
          (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.mul_le_mul_right _ hperiods
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · have hle : useAmount ≤ sl.remainingAmount := Nat.le_of_not_gt hgt
      simp only [hgt, ↓reduceIte] at h
      cases h
      exact Or.inr ⟨rfl, hle, rfl⟩

/-- Stronger induction form: if the whole fold succeeds and `lastReset`
never moved, no reset happened, so the total drawn plus what remains is
exactly the starting allowance. -/
private theorem fold_uses_aux :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount
  | [], sl, sl', h, _ => by
      simp only [List.foldlM_nil] at h
      have : sl = sl' := Except.ok.inj h
      subst this
      simp
  | (a, t) :: uses, sl, sl', h, hsame => by
      simp only [List.foldlM_cons] at h
      -- Unfold the bind on Except: the first use must succeed.
      cases hfirst : spendingLimitUse sl a t with
      | error e =>
          rw [hfirst] at h
          cases h
      | ok sl₁ =>
          rw [hfirst] at h
          -- lastReset is monotone along the fold, so the first step cannot
          -- have reset (that would move it strictly and never come back).
          have hmono : sl₁.lastReset ≤ sl'.lastReset := by
            -- general monotonicity, proved inline by induction on uses
            replace h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl₁ =
                .ok sl' := h
            clear hsame hfirst
            induction uses generalizing sl₁ with
            | nil =>
                simp only [List.foldlM_nil] at h
                have : sl₁ = sl' := Except.ok.inj h
                subst this
                exact Nat.le_refl _
            | cons u uses ih =>
                simp only [List.foldlM_cons] at h
                cases hstep : spendingLimitUse sl₁ u.1 u.2 with
                | error e =>
                    rw [hstep] at h
                    cases h
                | ok sl₂ =>
                    rw [hstep] at h
                    have h1 : sl₁.lastReset ≤ sl₂.lastReset := by
                      rcases spendingLimitUse_cases sl₁ sl₂ u.1 u.2 hstep with
                        hlt | ⟨heq, -, -⟩
                      · omega
                      · omega
                    exact Nat.le_trans h1 (ih sl₂ h)
          rcases spendingLimitUse_cases sl sl₁ a t hfirst with hlt | ⟨heq, hle, hrem⟩
          · omega
          · have hsame₁ : sl'.lastReset = sl₁.lastReset := by omega
            have ih := fold_uses_aux uses sl₁ sl' h hsame₁
            simp only [List.map_cons, List.sum_cons]
            omega

theorem spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := fold_uses_aux uses sl sl' h hsame
  omega

end LeanMultisig.Model

