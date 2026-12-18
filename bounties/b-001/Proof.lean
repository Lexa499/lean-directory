import TokenSwap

open TokenSwap

/-- Multiplying the two per-reserve share inequalities: if each effective
reserve grows at least as fast as the LP supply (in the cross-multiplied
sense), then `effectiveA * effectiveB / supply ^ 2` does not decrease. -/
private theorem lpShare_key {eA eB eA' eB' S S' : Nat}
    (hA : eA * S' ≤ S * eA') (hB : eB * S' ≤ S * eB') :
    eA * eB * S' ^ 2 ≤ eA' * eB' * S ^ 2 := by
  have h := Nat.mul_le_mul hA hB
  rw [Nat.pow_two, Nat.pow_two]
  have e1 : eA * eB * (S' * S') = (eA * S') * (eB * S') := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  have e2 : eA' * eB' * (S * S) = (S * eA') * (S * eB') := by
    simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [e1, e2]
  exact h

/-- A deposit minting `L ≤ u * S / e` LP tokens against reserve `e` keeps
that reserve's share: `e * (S + L) ≤ S * (e + u)`. -/
private theorem deposit_key {e S u L : Nat} (he : 0 < e) (hL : L ≤ u * S / e) :
    e * (S + L) ≤ S * (e + u) := by
  have h1 : L * e ≤ u * S := (Nat.le_div_iff_mul_le he).1 hL
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm e L, Nat.mul_comm e S, Nat.mul_comm S u]
  omega

/-- A withdrawal burning `a` LP tokens and paying out `out` with
`out * S ≤ a * e` keeps that reserve's share: `e * (S - a) ≤ S * (e - out)`. -/
private theorem withdraw_key {e S a out : Nat} (h : out * S ≤ a * e) :
    e * (S - a) ≤ S * (e - out) := by
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm e S, Nat.mul_comm e a, Nat.mul_comm S out]
  omega

private theorem add_sub_eq_of_le {v u o : Nat} (ho : o ≤ v) :
    (v + u) - o = (v - o) + u := by omega

private theorem sub_add_eq_of_le {lp amount m : Nat} (h : amount ≤ lp) :
    (lp - amount) + m = (lp + m) - amount := by omega

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  have eA := hp.effectiveA_pos
  have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply lpShare_key
    all_goals
      first
        | (rw [Nat.add_right_comm pool.lpSupply _ MINIMUM_LIQUIDITY, add_sub_eq_of_le oA]
           exact deposit_key eA (Nat.min_le_left _ _))
        | (rw [Nat.add_right_comm pool.lpSupply _ MINIMUM_LIQUIDITY, add_sub_eq_of_le oB]
           exact deposit_key eB (Nat.min_le_right _ _))
  | withdraw w w' amount minimumAOut minimumBOut h =>
    unfold withdrawLiquidity at h
    ok_facts h
    have hle : amount ≤ pool.lpSupply := by assumption
    simp only [Pool.effectiveA, Pool.effectiveB]
    apply lpShare_key
    · rw [sub_add_eq_of_le hle, Nat.sub_right_comm]
      exact withdraw_key (Nat.div_mul_le_self _ _)
    · rw [sub_add_eq_of_le hle, Nat.sub_right_comm]
      exact withdraw_key (Nat.div_mul_le_self _ _)
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      simp only [Pool.effectiveA, Pool.effectiveB]
      exact Nat.mul_le_mul_right _ (by assumption)
  | claim w w' h =>
    unfold claimAdminFees at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply lpShare_key
    all_goals
      rw [Nat.mul_comm (pool.lpSupply + MINIMUM_LIQUIDITY)]
      exact Nat.mul_le_mul_right _ (by omega)
