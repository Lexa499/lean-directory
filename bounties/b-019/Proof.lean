import LeanBunker.Action

open LeanSVM in
private theorem takeOpt_ok (p len off size : UInt64) (s s' : SvmState)
    (present : Bool) (vo no : UInt64)
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (present, vo, no) s') :
    s' = s ∧ s.readU8 (p + off) = (if present then 1 else 0) ∧
      no = off + 1 + (if present then size else 0) := by
  unfold LeanBunker.Action.takeOpt at h
  rw [LeanSVM.Verify.bind_ok_iff] at h
  obtain ⟨_, s1, h1, h⟩ := h
  rw [LeanSVM.Verify.require_ok_iff] at h1
  obtain ⟨-, hs1⟩ := h1
  rw [hs1] at h
  rw [LeanSVM.Verify.bind_ok_iff] at h
  obtain ⟨flag, s2, h2, h⟩ := h
  rw [LeanSVM.Verify.loadU8_ok_iff] at h2
  obtain ⟨hfv, hs2⟩ := h2
  subst hfv
  rw [hs2] at h
  by_cases hflag : s.readU8 (p + off) = 0
  · simp only [hflag, beq_self_eq_true, ↓reduceIte] at h
    cases h
    exact ⟨rfl, by simp [hflag], by simp⟩
  · have hne : (s.readU8 (p + off) == 0) = false := beq_false_of_ne hflag
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h3
    obtain ⟨hcond, hs3⟩ := h3
    rw [hs3] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    cases h
    exact ⟨rfl, by simp [hcond.1], by simp⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  rw [LeanSVM.Verify.bind_ok_iff] at h
  obtain ⟨_, s1, h1, h⟩ := h
  rw [LeanSVM.Verify.require_ok_iff] at h1
  obtain ⟨-, hs1⟩ := h1
  rw [hs1] at h
  rw [LeanSVM.Verify.bind_ok_iff] at h
  obtain ⟨tag, s2, h2, h⟩ := h
  rw [LeanSVM.Verify.loadU8_ok_iff] at h2
  obtain ⟨hfv, hs2⟩ := h2
  subst hfv
  rw [hs2] at h
  by_cases htag : s.readU8 (p + 0) = 0
  · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by
      exact beq_iff_eq.mpr htag
    simp only [hb, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h3
    obtain ⟨hlen, hs3⟩ := h3
    rw [hs3] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨lamports, s4, h4, h⟩ := h
    rw [LeanSVM.Verify.loadU64_ok_iff] at h4
    obtain ⟨-, hs4⟩ := h4
    rw [hs4] at h
    cases h
    left
    refine ⟨?_, ?_⟩
    · show s.readU8 (p + 0) = 0; exact htag
    · have : (len == LeanBunker.Action.WITHDRAW_LEN) = true := hlen
      simp [LeanBunker.Action.WITHDRAW_LEN] at this
      exact this
  have hb0 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = false := by
    exact beq_false_of_ne htag
  simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases htag : s.readU8 (p + 0) = 1
  · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by
      exact beq_iff_eq.mpr htag
    simp only [hb, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h3
    obtain ⟨hlen, hs3⟩ := h3
    rw [hs3] at h
    cases h
    right; left
    refine ⟨?_, ?_⟩
    · show s.readU8 (p + 0) = 1; exact htag
    · have : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = true := hlen
      simp [LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN] at this
      exact this
  have hb1 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = false := by
    exact beq_false_of_ne htag
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases htag : s.readU8 (p + 0) = 2
  · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true := by
      exact beq_iff_eq.mpr htag
    simp only [hb, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s3, h3, h⟩ := h
    obtain ⟨hs3, hflag1, ho1⟩ := takeOpt_ok p len 33 8 s s3 hasUnixTs tsOff o1 h3
    rw [hs3] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨⟨hasEpoch, epOff, o2⟩, s4, h4, h⟩ := h
    obtain ⟨hs4, hflag2, ho2⟩ := takeOpt_ok p len o1 8 s s4 hasEpoch epOff o2 h4
    rw [hs4] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨⟨hasCustodian, cuOff, o3⟩, s5, h5, h⟩ := h
    obtain ⟨hs5, hflag3, ho3⟩ := takeOpt_ok p len o2 32 s s5 hasCustodian cuOff o3 h5
    rw [hs5] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s6, h6, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h6
    obtain ⟨hlen, hs6⟩ := h6
    rw [hs6] at h
    have hlen' : o3 = len := by
      have : (o3 == len) = true := hlen
      exact beq_iff_eq.mp this
    have e1 : p + o1 = p + 34 + (if hasUnixTs then 8 else 0) := by
      rw [ho1]; cases hasUnixTs <;> simp [UInt64.add_assoc]
    have e2 : p + o2 = p + 35 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) := by
      rw [ho2, ho1]; cases hasUnixTs <;> cases hasEpoch <;> simp [UInt64.add_assoc]
    have elen : len = 36 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) +
        (if hasCustodian then 32 else 0) := by
      rw [← hlen', ho3, ho2, ho1]
      cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;> simp
    cases hasUnixTs <;> cases hasEpoch <;> simp only [reduceCtorEq, ↓reduceIte] at h <;>
      rw [LeanSVM.Verify.bind_ok_iff] at h <;>
      obtain ⟨unixTs, s7, h7, h⟩ := h <;>
      rw [LeanSVM.Verify.bind_ok_iff] at h <;>
      obtain ⟨epoch, s8, h8, h⟩ := h <;>
      cases h
    all_goals
      right; right; left
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show s.readU8 (p + 0) = 2; exact htag
      · exact hflag1
      · rw [← e1]; exact hflag2
      · rw [← e2]; exact hflag3
      · exact elen
  have hb2 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = false := by
    exact beq_false_of_ne htag
  simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases htag : s.readU8 (p + 0) = 3
  · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = true := by
      exact beq_iff_eq.mpr htag
    simp only [hb, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h3
    obtain ⟨hlen, hs3⟩ := h3
    rw [hs3] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨index, s4, h4, h⟩ := h
    rw [LeanSVM.Verify.loadU8_ok_iff] at h4
    obtain ⟨-, hs4⟩ := h4
    rw [hs4] at h
    cases h
    right; right; right; left
    refine ⟨?_, ?_⟩
    · show s.readU8 (p + 0) = 3; exact htag
    · have : (len == LeanBunker.Action.REPLACE_KEY_LEN) = true := hlen
      simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] at this
      omega
  have hb3 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = false := by
    exact beq_false_of_ne htag
  simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases htag : s.readU8 (p + 0) = 4
  · have hb : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = true := by
      exact beq_iff_eq.mpr htag
    simp only [hb, ↓reduceIte] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [LeanSVM.Verify.require_ok_iff] at h3
    obtain ⟨hlen, hs3⟩ := h3
    rw [hs3] at h
    rw [LeanSVM.Verify.bind_ok_iff] at h
    obtain ⟨threshold, s4, h4, h⟩ := h
    rw [LeanSVM.Verify.loadU8_ok_iff] at h4
    obtain ⟨-, hs4⟩ := h4
    rw [hs4] at h
    cases h
    right; right; right; right
    refine ⟨?_, ?_⟩
    · show s.readU8 (p + 0) = 4; exact htag
    · have : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = true := hlen
      simp [LeanBunker.Action.SET_THRESHOLD_LEN] at this
      exact this
  have hb4 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = false := by
    exact beq_false_of_ne htag
  simp only [hb4, Bool.false_eq_true, ↓reduceIte, LeanSVM.Verify.fail_ok_iff] at h
