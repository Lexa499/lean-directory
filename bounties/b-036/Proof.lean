import AmmMath.TickMath

open AmmMath.TickMath

/-!
Proof strategy for `sqrtPriceAtTick_strictMono`.

The ratio `ratioAtAbsTick a` drops by a factor of at most `999958 / 1000000`
at every step `a → a + 1` for `a < 443636`.  This is checked by kernel
evaluation only inside one block of 4096 consecutive values of `a` (the low
12 bits, factors for bits `1..11`) plus the 108 block boundaries; the high
factors (bits `12..18`) are shown to preserve the relative drop, losing at
most `1 / 1000000` of relative margin per factor step because every
intermediate value stays above `76162531`.  The three sign cases then follow
from the relative drop.
-/

/-- Factors for bits `1..11` (the low block). -/
private def lowF : List (Nat × Nat) :=
  [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
   (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
   (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
   (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)]

/-- Factors for bits `12..18` (the high part). -/
private def highF : List (Nat × Nat) :=
  [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00),
   (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c),
   (18, 0x2216e584f5fa)]

private theorem factors_split : FACTORS = lowF ++ highF := rfl

/-- The ratio after the seed and the low-block factors only. -/
private def r1 (a : Nat) : Nat :=
  applyBits a lowF (if a.testBit 0 then BIT0_FACTOR else Q64)

private theorem applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem ratio_eq (a : Nat) :
    ratioAtAbsTick a = applyBits a highF (r1 a) := by
  unfold ratioAtAbsTick r1
  rw [factors_split, applyBits_append]

private theorem applyBits_congr {a b : Nat} (L : List (Nat × Nat)) (x : Nat)
    (h : ∀ i c, (i, c) ∈ L → a.testBit i = b.testBit i) :
    applyBits a L x = applyBits b L x := by
  induction L generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits]
    rw [h i c (List.mem_cons_self ..)]
    exact ih _ (fun i c hm => h i c (List.mem_cons_of_mem _ hm))

private theorem testBit_low_eq {a b i : Nat} (hmod : a % 4096 = b % 4096)
    (hi : i < 12) : a.testBit i = b.testBit i := by
  have h1 := congrArg (fun n => n.testBit i) hmod
  change ((a % 2 ^ 12).testBit i) = ((b % 2 ^ 12).testBit i) at h1
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
  simp [hi] at h1
  exact h1

private theorem testBit_high_eq {a b : Nat} (hdiv : a / 4096 = b / 4096)
    (j : Nat) : a.testBit (j + 12) = b.testBit (j + 12) := by
  have h1 := congrArg (fun n => n.testBit j) hdiv
  change ((a / 2 ^ 12).testBit j) = ((b / 2 ^ 12).testBit j) at h1
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
  exact h1

private theorem r1_congr_mod {a b : Nat} (hmod : a % 4096 = b % 4096) :
    r1 a = r1 b := by
  unfold r1
  rw [testBit_low_eq hmod (by decide : 0 < 12)]
  apply applyBits_congr
  intro i c hm
  apply testBit_low_eq hmod
  have hi : ∀ p ∈ lowF, p.1 ≤ 11 := by decide
  have := hi (i, c) hm
  omega

private theorem applyBits_high_congr {a b : Nat} (hdiv : a / 4096 = b / 4096)
    (x : Nat) : applyBits a highF x = applyBits b highF x := by
  apply applyBits_congr
  intro i c hm
  have hi : ∀ p ∈ highF, 12 ≤ p.1 := by decide
  have h12 : 12 ≤ i := hi (i, c) hm
  have he : i = (i - 12) + 12 := by omega
  rw [he]
  exact testBit_high_eq hdiv (i - 12)

private theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyBits_le (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    simp only [applyBits]
    refine Nat.le_trans (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _) ?_
    split
    · exact mulShift_le_self _ _ hc
    · exact Nat.le_refl _

private theorem applyBits_ge (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono _ _ _ h
    · exact Nat.le_trans (mulShift_le_self _ _ hc) h

/-- Every ratio is at least `76162531` (all factors applied to the smaller seed). -/
private theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hinit : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hle : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide
  have h := applyBits_ge a FACTORS hle _ _ hinit
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  unfold ratioAtAbsTick
  omega

/-- One factor step loses at most `1 / 1000000` of relative margin, provided
the output stays at least `B`. -/
private theorem mulShift_step (x x' c B : Nat) (hB : 0 < B)
    (h : x' * 1000000 ≤ x * B) (hy : B ≤ mulShift x c) :
    mulShift x' c * 1000000 ≤ mulShift x c * (B + 1) := by
  unfold mulShift at hy ⊢
  have hQ : 0 < Q64 := by unfold Q64; decide
  have h1 : (x' * c / Q64) * Q64 ≤ x' * c := Nat.div_mul_le_self _ _
  have h2 : x * c < (x * c / Q64 + 1) * Q64 := by
    have hdm := Nat.div_add_mod (x * c) Q64
    have hm := Nat.mod_lt (x * c) hQ
    have he : (x * c / Q64 + 1) * Q64 = Q64 * (x * c / Q64) + Q64 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have key : (x' * c / Q64 * 1000000) * Q64 < ((x * c / Q64 + 1) * B) * Q64 := by
    calc (x' * c / Q64 * 1000000) * Q64
        = ((x' * c / Q64) * Q64) * 1000000 := by ac_rfl
      _ ≤ (x' * c) * 1000000 := Nat.mul_le_mul_right _ h1
      _ = (x' * 1000000) * c := by ac_rfl
      _ ≤ (x * B) * c := Nat.mul_le_mul_right _ h
      _ = (x * c) * B := by ac_rfl
      _ < ((x * c / Q64 + 1) * Q64) * B :=
          Nat.mul_lt_mul_right hB |>.mpr h2
      _ = ((x * c / Q64 + 1) * B) * Q64 := by ac_rfl
  have hlt := Nat.lt_of_mul_lt_mul_right key
  have e1 : (x * c / Q64 + 1) * B = (x * c / Q64) * B + B := by
    rw [Nat.add_mul, Nat.one_mul]
  have e2 : x * c / Q64 * (B + 1) = (x * c / Q64) * B + x * c / Q64 := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e2]
  rw [e1] at hlt
  exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.add_le_add_left hy _)

/-- Applying a list of factors preserves a relative drop, losing at most
`1 / 1000000` of margin per factor, as long as the final value stays large. -/
private theorem applyBits_preserve (a : Nat) (L : List (Nat × Nat))
    (hL : ∀ p ∈ L, p.2 ≤ Q64) (B x x' : Nat) (hB : 0 < B)
    (hB' : B + L.length ≤ 1000000)
    (h : x' * 1000000 ≤ x * B)
    (hfinal : B + L.length ≤ applyBits a L x') :
    applyBits a L x' * 1000000 ≤ applyBits a L x * (B + L.length) := by
  induction L generalizing B x x' with
  | nil =>
    simp only [applyBits, List.length_nil, Nat.add_zero] at hfinal ⊢
    exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hL (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hxx : x' ≤ x := by
      by_cases hle : x' ≤ x
      · exact hle
      · exfalso
        have h1 : (x + 1) * 1000000 ≤ x' * 1000000 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : x * B ≤ x * 1000000 :=
          Nat.mul_le_mul_left _ (by simp only [List.length_cons] at hB'; omega)
        have e : (x + 1) * 1000000 = x * 1000000 + 1000000 := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    cases htb : a.testBit i with
    | true =>
      simp only [applyBits, htb, ite_true, List.length_cons] at hfinal ⊢
      have hfin' : (B + 1) + rest.length ≤ applyBits a rest (mulShift x' c) := by
        omega
      have hy : B ≤ mulShift x c := by
        have hle1 : applyBits a rest (mulShift x' c) ≤ mulShift x' c :=
          applyBits_le a rest hrest _
        have hle2 : mulShift x' c ≤ mulShift x c := mulShift_mono _ _ _ hxx
        omega
      have hstep : mulShift x' c * 1000000 ≤ mulShift x c * (B + 1) :=
        mulShift_step x x' c B hB h hy
      have hih := ih hrest (B + 1) (mulShift x c) (mulShift x' c)
        (by omega) (by simp only [List.length_cons] at hB'; omega) hstep hfin'
      have he : B + (rest.length + 1) = (B + 1) + rest.length := by omega
      rw [he]
      exact hih
    | false =>
      simp only [applyBits, htb, Bool.false_eq_true, ite_false, List.length_cons] at hfinal ⊢
      have hfin' : B + rest.length ≤ applyBits a rest x' := by omega
      have hih := ih hrest B x x' hB
        (by simp only [List.length_cons] at hB'; omega) h hfin'
      refine Nat.le_trans hih (Nat.mul_le_mul_left _ ?_)
      omega

/-- Kernel-checked relative drop inside one low block. -/
private def checkLow : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, a, prev =>
    let r := r1 (a + 1)
    if r * 1000000 ≤ prev * 999951 then checkLow n (a + 1) r else false

private theorem checkLow_spec (n a prev : Nat) (hprev : prev = r1 a)
    (h : checkLow n a prev = true) (k : Nat) (hk : k < n) :
    r1 (a + k + 1) * 1000000 ≤ r1 (a + k) * 999951 := by
  induction n generalizing a prev k with
  | zero => omega
  | succ n ih =>
    simp only [checkLow] at h
    by_cases hc : r1 (a + 1) * 1000000 ≤ prev * 999951
    · rw [ite_eq_left hc] at h
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        rw [← hprev]
        exact hc
      | succ k =>
        have h' := ih (a + 1) (r1 (a + 1)) rfl h k (by omega)
        have e1 : a + (k + 1) + 1 = (a + 1) + k + 1 := by omega
        have e2 : a + (k + 1) = (a + 1) + k := by omega
        rw [e1, e2]
        exact h'
    · rw [ite_eq_right hc] at h
      exact absurd h (by decide)

set_option maxRecDepth 10000 in
private theorem checkLow_true : checkLow 4095 0 (r1 0) = true := by decide +kernel

/-- Kernel-checked relative drop at the 108 block boundaries. -/
private def checkB : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, h =>
    if ratioAtAbsTick (4096 * (h + 1)) * 1000000
        ≤ ratioAtAbsTick (4096 * (h + 1) - 1) * 999958
    then checkB n (h + 1) else false

private theorem checkB_spec (n h : Nat) (hc : checkB n h = true)
    (k : Nat) (hk : k < n) :
    ratioAtAbsTick (4096 * (h + k + 1)) * 1000000
      ≤ ratioAtAbsTick (4096 * (h + k + 1) - 1) * 999958 := by
  induction n generalizing h k with
  | zero => omega
  | succ n ih =>
    simp only [checkB] at hc
    by_cases hcond : ratioAtAbsTick (4096 * (h + 1)) * 1000000
        ≤ ratioAtAbsTick (4096 * (h + 1) - 1) * 999958
    · rw [ite_eq_left hcond] at hc
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        exact hcond
      | succ k =>
        have h' := ih (h + 1) hc k (by omega)
        have e : h + (k + 1) + 1 = (h + 1) + k + 1 := by omega
        rw [e]
        exact h'
    · rw [ite_eq_right hcond] at hc
      exact absurd hc (by decide)

set_option maxRecDepth 10000 in
private theorem checkB_true : checkB 108 0 = true := by decide +kernel

/-- One-step relative drop of the ratio. -/
private theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) * 1000000 ≤ ratioAtAbsTick a * 999958 := by
  by_cases hb : (a + 1) % 4096 = 0
  · -- Block boundary: `a + 1 = 4096 * h` with `1 ≤ h ≤ 108`.
    have hh : 1 ≤ (a + 1) / 4096 ∧ (a + 1) / 4096 ≤ 108 := by omega
    have hspec := checkB_spec 108 0 checkB_true ((a + 1) / 4096 - 1) (by omega)
    have e1 : 4096 * (0 + ((a + 1) / 4096 - 1) + 1) = a + 1 := by omega
    rw [e1] at hspec
    have e2 : a + 1 - 1 = a := by omega
    rw [e2] at hspec
    exact hspec
  · -- Inside a block: low part drops, high factors preserve the drop.
    have hlow : a % 4096 < 4095 := by omega
    have hmod1 : (a + 1) % 4096 = a % 4096 + 1 := by omega
    have hdiv : (a + 1) / 4096 = a / 4096 := by omega
    have hspec := checkLow_spec 4095 0 (r1 0) rfl checkLow_true (a % 4096)
      (by omega)
    simp only [Nat.zero_add] at hspec
    have hr1 : r1 (a + 1) * 1000000 ≤ r1 a * 999951 := by
      have e1 : r1 (a + 1) = r1 (a % 4096 + 1) := by
        apply r1_congr_mod
        rw [hmod1]
        omega
      have e2 : r1 a = r1 (a % 4096) := by
        apply r1_congr_mod
        omega
      rw [e1, e2]
      exact hspec
    rw [ratio_eq (a + 1), ratio_eq a, applyBits_high_congr hdiv]
    have hL : ∀ p ∈ highF, p.2 ≤ Q64 := by decide
    have hfinal : 999951 + highF.length ≤ applyBits a highF (r1 (a + 1)) := by
      have hge := ratio_ge (a + 1)
      rw [ratio_eq (a + 1), applyBits_high_congr hdiv] at hge
      have hlen : highF.length = 7 := rfl
      omega
    have hpres := applyBits_preserve a highF hL 999951 (r1 a) (r1 (a + 1))
      (by decide) (by decide) hr1 hfinal
    have hlen : highF.length = 7 := rfl
    rw [hlen] at hpres
    have e : 999951 + 7 = 999958 := by decide
    rw [e] at hpres
    exact hpres

/-- Relative drop over any positive number of steps. -/
private theorem ratio_rel (a d : Nat) (hd : 0 < d) (h : a + d ≤ 443636) :
    ratioAtAbsTick (a + d) * 1000000 ≤ ratioAtAbsTick a * 999958 := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simpa using ratio_step a (by omega)
    · have hih := ih a (by omega) (by omega)
      have hstep := ratio_step (a + d) (by omega)
      have hle : ratioAtAbsTick (a + d + 1) ≤ ratioAtAbsTick (a + d) := by
        apply Nat.le_of_mul_le_mul_right (c := 1000000) _ (by decide)
        exact Nat.le_trans hstep (Nat.mul_le_mul_left _ (by decide))
      have e : a + (d + 1) = a + d + 1 := by omega
      rw [e]
      calc ratioAtAbsTick (a + d + 1) * 1000000
          ≤ ratioAtAbsTick (a + d) * 1000000 := Nat.mul_le_mul_right _ hle
        _ ≤ ratioAtAbsTick a * 999958 := hih

private theorem ratio_lt {a a' : Nat} (h : a < a') (ha' : a' ≤ 443636) :
    ratioAtAbsTick a' < ratioAtAbsTick a := by
  have hrel := ratio_rel a (a' - a) (by omega) (by omega)
  rw [show a + (a' - a) = a' by omega] at hrel
  apply Nat.lt_of_mul_lt_mul_right (a := 1000000)
  calc ratioAtAbsTick a' * 1000000
      ≤ ratioAtAbsTick a * 999958 := hrel
    _ < ratioAtAbsTick a * 1000000 := by
        have hpos : 0 < ratioAtAbsTick a := by
          have := ratio_ge a
          omega
        have hlt : 999958 * ratioAtAbsTick a < 1000000 * ratioAtAbsTick a :=
          Nat.mul_lt_mul_right hpos |>.mpr (by decide)
        have e1 : ratioAtAbsTick a * 999958 = 999958 * ratioAtAbsTick a := by
          ac_rfl
        have e2 : ratioAtAbsTick a * 1000000 = 1000000 * ratioAtAbsTick a := by
          ac_rfl
        omega

/-- Positive ticks: a relative drop of the ratio strictly raises the quotient. -/
private theorem div_lt_of_rel (R R' : Nat) (hR' : 0 < R') (hRle : R ≤ Q64)
    (hrel : R' * 1000000 ≤ R * 999958) :
    U128_MAX / R < U128_MAX / R' := by
  suffices h : U128_MAX / R + 1 ≤ U128_MAX / R' by omega
  rw [Nat.le_div_iff_mul_le hR']
  apply Nat.le_of_mul_le_mul_right (c := 1000000) _ (by decide)
  calc ((U128_MAX / R + 1) * R') * 1000000
      = (U128_MAX / R + 1) * (R' * 1000000) := by ac_rfl
    _ ≤ (U128_MAX / R + 1) * (R * 999958) := Nat.mul_le_mul_left _ hrel
    _ = (U128_MAX / R) * (R * 999958) + R * 999958 := by
        rw [Nat.add_mul, Nat.one_mul]
    _ = ((U128_MAX / R) * R) * 999958 + R * 999958 := by
        rw [← Nat.mul_assoc]
    _ ≤ U128_MAX * 999958 + Q64 * 999958 :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
          (Nat.mul_le_mul_right _ hRle)
    _ ≤ U128_MAX * 1000000 := by
        unfold U128_MAX Q64
        decide

/-- Crossing zero: a positive tick's price exceeds `Q64`. -/
private theorem q64_lt_div (R' : Nat) (hR' : 0 < R')
    (hrel : R' * 1000000 ≤ Q64 * 999958) :
    Q64 < U128_MAX / R' := by
  suffices h : Q64 + 1 ≤ U128_MAX / R' by omega
  rw [Nat.le_div_iff_mul_le hR']
  apply Nat.le_of_mul_le_mul_right (c := 1000000) _ (by decide)
  calc ((Q64 + 1) * R') * 1000000
      = (Q64 + 1) * (R' * 1000000) := by ac_rfl
    _ ≤ (Q64 + 1) * (Q64 * 999958) := Nat.mul_le_mul_left _ hrel
    _ ≤ U128_MAX * 1000000 := by
        unfold U128_MAX Q64
        decide

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hlo' : -443636 ≤ t := hlo
  have hhi' : t' ≤ 443636 := hhi
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact ratio_lt (by omega) (by omega)
  · by_cases ht : 0 < t
    · have ht'pos : 0 < t' := by omega
      have hrel := ratio_rel t.natAbs (t'.natAbs - t.natAbs) (by omega) (by omega)
      rw [show t.natAbs + (t'.natAbs - t.natAbs) = t'.natAbs by omega] at hrel
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht, ite_eq_left ht'pos]
      exact div_lt_of_rel _ _
        (sqrt_price_at_tick_well_defined t').1
        (sqrt_price_at_tick_well_defined t).2.1
        hrel
    · have ht'pos : 0 < t' := by omega
      have hle : sqrtPriceAtTick t ≤ Q64 :=
        (sqrt_price_at_tick_well_defined t).2.2.2.1 (by omega)
      have hrel := ratio_rel 0 t'.natAbs (by omega) (by omega)
      simp only [Nat.zero_add] at hrel
      have hr0 : ratioAtAbsTick 0 = Q64 := rfl
      rw [hr0] at hrel
      have hgt : Q64 < sqrtPriceAtTick t' := by
        unfold sqrtPriceAtTick
        rw [ite_eq_left ht'pos]
        exact q64_lt_div _ (sqrt_price_at_tick_well_defined t').1 hrel
      omega
