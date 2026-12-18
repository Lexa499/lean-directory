import Geppetto

open LeanSVM in
private theorem mem_writeU64_outside_nat (s : SvmState) (a x v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hout : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only []
  repeat' split
  all_goals
    first
      | rfl
      | (rename_i hbeq
         exfalso
         have hx := beq_iff_eq.mp hbeq
         have hxt : x.toNat = a.toNat + 0 ∨ x.toNat = a.toNat + 1 ∨
             x.toNat = a.toNat + 2 ∨ x.toNat = a.toNat + 3 ∨
             x.toNat = a.toNat + 4 ∨ x.toNat = a.toNat + 5 ∨
             x.toNat = a.toNat + 6 ∨ x.toNat = a.toNat + 7 := by
           have h1 : (1 : UInt64).toNat = 1 := rfl
           have h2 : (2 : UInt64).toNat = 2 := rfl
           have h4 : (4 : UInt64).toNat = 4 := rfl
           rw [hx]
           try repeat rw [UInt64.toNat_add]
           omega
         omega)

open LeanSVM in
private theorem readU64_ext_bytes (s t : SvmState) (b : UInt64)
    (h : ∀ k : UInt64, k < 8 → s.mem (b + k) = t.mem (b + k)) :
    s.readU64 b = t.readU64 b := by
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  have e7 := h 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.add_zero] at e0
  have a41 : b + 4 + 1 = b + 5 := by simp [UInt64.add_assoc]
  have a42 : b + 4 + 2 = b + 6 := by simp [UInt64.add_assoc]
  have a43 : b + 4 + 3 = b + 7 := by simp [UInt64.add_assoc]
  rw [a41, a42, a43, e0, e1, e2, e3, e4, e5, e6, e7]

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Nat bounds
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have := UInt64.le_iff_toNat_le.mp htgt
    have h1 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hlit : (8 : UInt64).toNat = 8 ∧ (40 : UInt64).toNat = 40 ∧
      (48 : UInt64).toNat = 48 ∧ (56 : UInt64).toNat = 56 ∧
      (64 : UInt64).toNat = 64 ∧ (72 : UInt64).toNat = 72 ∧
      (80 : UInt64).toNat = 80 ∧ (88 : UInt64).toNat = 88 ∧
      (96 : UInt64).toNat = 96 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hR : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp hrec
    have h1 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have htoNat : ∀ off : UInt64, off.toNat ≤ 104 →
      (target + off).toNat = target.toNat + off.toNat := by
    intro off hoff
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have hle := UInt64.le_iff_toNat_le.mp hd
      have e1 : (recipient + ABI.accLamportsOffset + 8).toNat =
          (recipient + ABI.accLamportsOffset).toNat + 8 := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), hlit.1]
      have e2 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 :=
        htoNat 40 (by decide)
      omega
    · right
      have hle := UInt64.le_iff_toNat_le.mp hd
      have e1 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        have : target + ABI.accDataOffset + 8 = target + 96 := by
          show target + 88 + 8 = target + 96
          simp [UInt64.add_assoc]
        rw [this, htoNat 96 (by decide), hlit.2.2.2.2.2.2.2.2]
      omega
  -- peel close
  unfold Geppetto.AccountView.close at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hw1, h⟩
  obtain ⟨-, hs1⟩ := (LeanSVM.Verify.requireWritable_ok_iff _ _ _ _).mp hw1
  rw [hs1] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hw2, h⟩
  obtain ⟨-, hs2⟩ := (LeanSVM.Verify.requireWritable_ok_iff _ _ _ _).mp hw2
  rw [hs2] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨same, s3, hsame, h⟩
  obtain ⟨-, hs3⟩ := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ _ _ _).mp hsame
  rw [hs3] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, hreq, h⟩
  rw [LeanSVM.Verify.require_ok_iff] at hreq
  obtain ⟨-, hs4⟩ := hreq
  rw [hs4] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨lam, s5, hlam, h⟩
  have hlamEq : lam = s.readU64 (target + ABI.accLamportsOffset) := by
    unfold AccountView.lamports at hlam
    rw [LeanSVM.Verify.rawLoadU64_ok_iff] at hlam
    exact hlam.1
  have hs5 : s5 = s := by
    unfold AccountView.lamports at hlam
    rw [LeanSVM.Verify.rawLoadU64_ok_iff] at hlam
    exact hlam.2
  rw [hs5] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨recLam, s6, hrecLam, h⟩
  have hrecLamEq : recLam = s.readU64 (recipient + ABI.accLamportsOffset) := by
    unfold AccountView.lamports at hrecLam
    rw [LeanSVM.Verify.rawLoadU64_ok_iff] at hrecLam
    exact hrecLam.1
  have hs6 : s6 = s := by
    unfold AccountView.lamports at hrecLam
    rw [LeanSVM.Verify.rawLoadU64_ok_iff] at hrecLam
    exact hrecLam.2
  rw [hs6] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨newRec, s7, hadd, h⟩
  obtain ⟨-, hnewRec, -, hs7⟩ := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ _ _ _).mp hadd
  rw [hs7] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s8, hstore1, h⟩
  have hs8 : s8 = s.writeU64 (target + ABI.accLamportsOffset) 0 := by
    unfold AccountView.setLamports rawStoreU64 at hstore1
    cases hstore1
    rfl
  rw [hs8] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s9, hstore2, h⟩
  have hs9 : s9 = (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
      (recipient + ABI.accLamportsOffset) newRec := by
    unfold AccountView.setLamports rawStoreU64 at hstore2
    cases hstore2
    rfl
  rw [hs9] at h
  rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨dlen, s10, hdlen, h⟩
  have hs10 : s10 = (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
      (recipient + ABI.accLamportsOffset) newRec := by
    unfold AccountView.dataLen at hdlen
    rw [LeanSVM.Verify.rawLoadU64_ok_iff] at hdlen
    exact hdlen.2
  rw [hs10] at h
  -- optional discriminator store, then data_len store, then owner stores
  by_cases hd : dlen ≥ 8
  · rw [ite_eq_left hd] at h
    rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s11, hstore3, h⟩
    have hs11 : s11 = ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).writeU64
        (AccountView.dataPtr target) 0 := by
      unfold rawStoreU64 at hstore3
      cases hstore3
      rfl
    rw [hs11] at h
    rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s12, hstore4, h⟩
    have hs12 : s12 = (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).writeU64
        (AccountView.dataPtr target) 0).writeU64 (target + ABI.accDataLenOffset) 0 := by
      unfold rawStoreU64 at hstore4
      cases hstore4
      rfl
    rw [hs12] at h
    have hs' : s' = (((((((s.writeU64 (target + 72) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).writeU64
        (target + 88) 0).writeU64 (target + 80) 0).writeU64
        (target + 40) 0).writeU64 (target + 48) 0).writeU64
        (target + 56) 0).writeU64 (target + 64) 0 := by
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s13, hstore5, h⟩
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s14, hstore6, h⟩
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s15, hstore7, h⟩
      unfold rawStoreU64 at hstore5 hstore6 hstore7 h
      cases hstore5; cases hstore6; cases hstore7; cases h
      have e48 : AccountView.ownerPtr target + 8 = target + 48 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      have e56 : AccountView.ownerPtr target + 16 = target + 56 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      have e64 : AccountView.ownerPtr target + 24 = target + 64 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      rw [e48, e56, e64]
      rfl
    -- goals in the dlen ≥ 8 branch
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- target lamports zero
      have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (target + ABI.accLamportsOffset + k) =
            (s.writeU64 (target + 72) 0).mem (target + ABI.accLamportsOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (target + ABI.accLamportsOffset + k).toNat =
            target.toNat + 72 + k.toNat := by
          have e : target + ABI.accLamportsOffset + k = target + (72 + k) := by
            show target + 72 + k = target + (72 + k)
            simp [UInt64.add_assoc]
          rw [e, htoNat (72 + k) (by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
            UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 80 (by decide)]; omega)
              (by rw [htoNat 80 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 88 (by decide)]; omega)
              (by rw [htoNat 88 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by omega)
              (by rw [hx]; omega)]
      rw [readU64_ext_bytes s' (s.writeU64 (target + 72) 0) _ hbytes]
      show (s.writeU64 (target + 72) 0).readU64 (target + 72) = 0
      rw [SvmState.readU64_writeU64_same]
    · -- recipient gains
      have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (recipient + ABI.accLamportsOffset + k) =
            ((s.writeU64 (target + 72) 0).writeU64
              (recipient + ABI.accLamportsOffset) newRec).mem
              (recipient + ABI.accLamportsOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (recipient + ABI.accLamportsOffset + k).toNat =
            (recipient + ABI.accLamportsOffset).toNat + k.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 80 (by decide)]; omega)
              (by rw [htoNat 80 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 88 (by decide)]; omega)
              (by rw [htoNat 88 (by decide), hx]; omega)]
      rw [readU64_ext_bytes s' _ _ hbytes, SvmState.readU64_writeU64_same,
        hnewRec, hrecLamEq, hlamEq]
    · -- data_len zero
      have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (target + ABI.accDataLenOffset + k) =
            (s.writeU64 (target + 80) 0).mem (target + ABI.accDataLenOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (target + ABI.accDataLenOffset + k).toNat =
            target.toNat + 80 + k.toNat := by
          have e : target + ABI.accDataLenOffset + k = target + (80 + k) := by
            show target + 80 + k = target + (80 + k)
            simp [UInt64.add_assoc]
          rw [e, htoNat (80 + k) (by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
            UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 80 (by decide)]; omega)
          (by rw [htoNat 80 (by decide), hx]; omega)
          (by rw [htoNat 80 (by decide), hx]; omega) |>.trans
          (LeanSVM.CPI.mem_writeU64_zero_inside s (target + 80)
            (target + ABI.accDataLenOffset + k)
            (by rw [htoNat 80 (by decide)]; omega)
            (by rw [htoNat 80 (by decide), hx]; omega)
            (by rw [htoNat 80 (by decide), hx]; omega)).symm
      rw [readU64_ext_bytes s' (s.writeU64 (target + 80) 0) _ hbytes]
      show (s.writeU64 (target + 80) 0).readU64 (target + 80) = 0
      rw [SvmState.readU64_writeU64_same]
    · intro k hk
      have hkNat : k.toNat < 32 := by
        have := UInt64.lt_iff_toNat_lt.mp hk
        simpa using this
      have hx : (target + ABI.accOwnerOffset + k).toNat =
          target.toNat + 40 + k.toNat := by
        have e : target + ABI.accOwnerOffset + k = target + (40 + k) := by
          show target + 40 + k = target + (40 + k)
          simp [UInt64.add_assoc]
        rw [e, htoNat (40 + k) (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
          UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hs']
      by_cases hk8 : k.toNat < 8
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 40 (by decide)]; omega)
          (by rw [htoNat 40 (by decide), hx]; omega)
          (by rw [htoNat 40 (by decide), hx]; omega)
      by_cases hk16 : k.toNat < 16
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 48 (by decide)]; omega)
          (by rw [htoNat 48 (by decide), hx]; omega)
          (by rw [htoNat 48 (by decide), hx]; omega)
      by_cases hk24 : k.toNat < 24
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 56 (by decide)]; omega)
          (by rw [htoNat 56 (by decide), hx]; omega)
          (by rw [htoNat 56 (by decide), hx]; omega)
      · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 64 (by decide)]; omega)
          (by rw [htoNat 64 (by decide), hx]; omega)
          (by rw [htoNat 64 (by decide), hx]; omega)
  · -- dlen < 8 branch: no discriminator store
    rw [ite_eq_right hd] at h
    rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s12, hstore4, h⟩
    have hs12 : s12 = ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).writeU64
        (target + ABI.accDataLenOffset) 0 := by
      unfold rawStoreU64 at hstore4
      cases hstore4
      rfl
    rw [hs12] at h
    have hs' : s' = ((((((s.writeU64 (target + 72) 0).writeU64
        (recipient + ABI.accLamportsOffset) newRec).writeU64
        (target + 80) 0).writeU64
        (target + 40) 0).writeU64 (target + 48) 0).writeU64
        (target + 56) 0).writeU64 (target + 64) 0 := by
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s13, hstore5, h⟩
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s14, hstore6, h⟩
      rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp h with ⟨_, s15, hstore7, h⟩
      unfold rawStoreU64 at hstore5 hstore6 hstore7 h
      cases hstore5; cases hstore6; cases hstore7; cases h
      have e48 : AccountView.ownerPtr target + 8 = target + 48 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      have e56 : AccountView.ownerPtr target + 16 = target + 56 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      have e64 : AccountView.ownerPtr target + 24 = target + 64 := by
        unfold AccountView.ownerPtr
        rw [UInt64.add_assoc]
        rfl
      rw [e48, e56, e64]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (target + ABI.accLamportsOffset + k) =
            (s.writeU64 (target + 72) 0).mem (target + ABI.accLamportsOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (target + ABI.accLamportsOffset + k).toNat =
            target.toNat + 72 + k.toNat := by
          have e : target + ABI.accLamportsOffset + k = target + (72 + k) := by
            show target + 72 + k = target + (72 + k)
            simp [UInt64.add_assoc]
          rw [e, htoNat (72 + k) (by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
            UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 80 (by decide)]; omega)
              (by rw [htoNat 80 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by omega)
              (by rw [hx]; omega)]
      rw [readU64_ext_bytes s' (s.writeU64 (target + 72) 0) _ hbytes]
      show (s.writeU64 (target + 72) 0).readU64 (target + 72) = 0
      rw [SvmState.readU64_writeU64_same]
    · have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (recipient + ABI.accLamportsOffset + k) =
            ((s.writeU64 (target + 72) 0).writeU64
              (recipient + ABI.accLamportsOffset) newRec).mem
              (recipient + ABI.accLamportsOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (recipient + ABI.accLamportsOffset + k).toNat =
            (recipient + ABI.accLamportsOffset).toNat + k.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 80 (by decide)]; omega)
              (by rw [htoNat 80 (by decide), hx]; omega)]
      rw [readU64_ext_bytes s' _ _ hbytes, SvmState.readU64_writeU64_same,
        hnewRec, hrecLamEq, hlamEq]
    · have hbytes : ∀ k : UInt64, k < 8 →
          s'.mem (target + ABI.accDataLenOffset + k) =
            (s.writeU64 (target + 80) 0).mem (target + ABI.accDataLenOffset + k) := by
        intro k hk
        have hkNat : k.toNat < 8 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        have hx : (target + ABI.accDataLenOffset + k).toNat =
            target.toNat + 80 + k.toNat := by
          have e : target + ABI.accDataLenOffset + k = target + (80 + k) := by
            show target + 80 + k = target + (80 + k)
            simp [UInt64.add_assoc]
          rw [e, htoNat (80 + k) (by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
            UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hs']
        rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 40 (by decide)]; omega)
              (by rw [htoNat 40 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 80 (by decide)]; omega)
          (by rw [htoNat 80 (by decide), hx]; omega)
          (by rw [htoNat 80 (by decide), hx]; omega) |>.trans
          (LeanSVM.CPI.mem_writeU64_zero_inside s (target + 80)
            (target + ABI.accDataLenOffset + k)
            (by rw [htoNat 80 (by decide)]; omega)
            (by rw [htoNat 80 (by decide), hx]; omega)
            (by rw [htoNat 80 (by decide), hx]; omega)).symm
      rw [readU64_ext_bytes s' (s.writeU64 (target + 80) 0) _ hbytes]
      show (s.writeU64 (target + 80) 0).readU64 (target + 80) = 0
      rw [SvmState.readU64_writeU64_same]
    · intro k hk
      have hkNat : k.toNat < 32 := by
        have := UInt64.lt_iff_toNat_lt.mp hk
        simpa using this
      have hx : (target + ABI.accOwnerOffset + k).toNat =
          target.toNat + 40 + k.toNat := by
        have e : target + ABI.accOwnerOffset + k = target + (40 + k) := by
          show target + 40 + k = target + (40 + k)
          simp [UInt64.add_assoc]
        rw [e, htoNat (40 + k) (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
          UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hs']
      by_cases hk8 : k.toNat < 8
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 48 (by decide)]; omega)
              (by rw [htoNat 48 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 40 (by decide)]; omega)
          (by rw [htoNat 40 (by decide), hx]; omega)
          (by rw [htoNat 40 (by decide), hx]; omega)
      by_cases hk16 : k.toNat < 16
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega),
          mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 56 (by decide)]; omega)
              (by rw [htoNat 56 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 48 (by decide)]; omega)
          (by rw [htoNat 48 (by decide), hx]; omega)
          (by rw [htoNat 48 (by decide), hx]; omega)
      by_cases hk24 : k.toNat < 24
      · rw [mem_writeU64_outside_nat _ _ _ _ (by rw [htoNat 64 (by decide)]; omega)
              (by rw [htoNat 64 (by decide), hx]; omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 56 (by decide)]; omega)
          (by rw [htoNat 56 (by decide), hx]; omega)
          (by rw [htoNat 56 (by decide), hx]; omega)
      · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
          (by rw [htoNat 64 (by decide)]; omega)
          (by rw [htoNat 64 (by decide), hx]; omega)
          (by rw [htoNat 64 (by decide), hx]; omega)
