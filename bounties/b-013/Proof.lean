import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
private theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {c : UInt64} {s s' : SvmState} (h : (m >>= f) s = .err c s') :
    m s = .err c s' ∨ ∃ a s1, m s = .ok a s1 ∧ f a s1 = .err c s' := by
  cases hm : m s with
  | err c' s'' =>
    left
    simp only [Bind.bind, SolanaM.bind, hm, SvmStep.err.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | ok a s1 =>
    right
    exact ⟨a, s1, rfl, by simpa only [Bind.bind, SolanaM.bind, hm] using h⟩

open LeanSVM LeanSVM.Verify in
private theorem require_err {cond : Bool} {code c : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond code s = .err c s') : c = code := by
  unfold SolanaM.require at h
  cases cond <;> simp [SolanaM.pure, SolanaM.fail] at h
  exact h.1.symm

open LeanSVM LeanSVM.Verify in
private theorem rawLoadU64_never_err {ptr c : UInt64} {s s' : SvmState}
    (h : rawLoadU64 ptr s = .err c s') : False := by
  unfold rawLoadU64 at h; cases h

open LeanSVM LeanSVM.Verify in
private theorem rawLoadU8_never_err {ptr c : UInt64} {s s' : SvmState}
    (h : rawLoadU8 ptr s = .err c s') : False := by
  unfold rawLoadU8 at h; cases h

open LeanSVM LeanSVM.Verify in
private theorem loadU64_never_err {ptr off c : UInt64} {s s' : SvmState}
    (h : loadU64 ptr off s = .err c s') : False :=
  rawLoadU64_never_err h

open LeanSVM LeanSVM.Verify in
private theorem rawStoreU64_never_err {ptr v c : UInt64} {s s' : SvmState}
    (h : rawStoreU64 ptr v s = .err c s') : False := by
  unfold rawStoreU64 at h; cases h

open LeanSVM LeanSVM.Verify in
private theorem pubkeyEq_never_err {p1 p2 c : UInt64} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .err c s') : False := by
  have hok : pubkeyEq p1 p2 s =
      .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
    (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩
  rw [hok] at h; cases h

open LeanSVM LeanSVM.Verify in
private theorem requireSigner_err {acc : AccountView} {err c : UInt64} {s s' : SvmState}
    (h : AccountView.requireSigner acc err s = .err c s') : c = err := by
  unfold AccountView.requireSigner AccountView.isSigner at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · rcases bind_err h with h | ⟨_, s2, _, h⟩
    · exact (rawLoadU8_never_err h).elim
    · cases h
  · exact require_err h

open LeanSVM LeanSVM.Verify in
private theorem requireWritable_err {acc : AccountView} {err c : UInt64} {s s' : SvmState}
    (h : AccountView.requireWritable acc err s = .err c s') : c = err := by
  unfold AccountView.requireWritable AccountView.isWritable at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · rcases bind_err h with h | ⟨_, s2, _, h⟩
    · exact (rawLoadU8_never_err h).elim
    · cases h
  · exact require_err h

open LeanSVM LeanSVM.Verify in
private theorem requireNonDup_err {acc : AccountView} {err c : UInt64} {s s' : SvmState}
    (h : AccountView.requireNonDup acc err s = .err c s') : c = err := by
  unfold AccountView.requireNonDup at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · exact (rawLoadU8_never_err h).elim
  · exact require_err h

open LeanSVM LeanSVM.Verify in
private theorem requireKeyEq_err {p1 p2 err c : UInt64} {s s' : SvmState}
    (h : requireKeyEq p1 p2 err s = .err c s') : c = err := by
  unfold requireKeyEq at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · exact (pubkeyEq_never_err h).elim
  · exact require_err h

open LeanSVM LeanSVM.Verify in
private theorem pubkeyCopy_never_err {dst src c : UInt64} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .err c s') : False := by
  unfold pubkeyCopy at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · exact rawLoadU64_never_err h
  rcases bind_err h with h | ⟨_, s2, _, h⟩
  · exact rawStoreU64_never_err h
  rcases bind_err h with h | ⟨_, s3, _, h⟩
  · exact rawLoadU64_never_err h
  rcases bind_err h with h | ⟨_, s4, _, h⟩
  · exact rawStoreU64_never_err h
  rcases bind_err h with h | ⟨_, s5, _, h⟩
  · exact rawLoadU64_never_err h
  rcases bind_err h with h | ⟨_, s6, _, h⟩
  · exact rawStoreU64_never_err h
  rcases bind_err h with h | ⟨_, s7, _, h⟩
  · exact rawLoadU64_never_err h
  exact rawStoreU64_never_err h

open LeanSVM LeanSVM.Verify in
private theorem writeDataU64_never_err {acc : AccountView} {off v c : UInt64}
    {s s' : SvmState} (h : AccountView.writeDataU64 acc off v s = .err c s') : False :=
  rawStoreU64_never_err h

open LeanSVM LeanSVM.Verify in
private theorem skipAccounts_ok (cursor : Ptr) (rem : UInt64) (s : SvmState) :
    ∃ p, Input.skipAccounts cursor rem s = .ok p s := by
  suffices ∀ (n : Nat) (c : Ptr) (r : UInt64), r.toNat = n →
      ∃ p, Input.skipAccounts c r s = .ok p s from this rem.toNat cursor rem rfl
  intro n
  induction n with
  | zero =>
    intro c r hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    refine ⟨c, ?_⟩
    unfold Input.skipAccounts
    simp [Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro c r hr
    have hne : r ≠ 0 := fun h0 => by subst h0; cases hr
    have hsub : (r - 1).toNat = k := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
      omega
    rw [Input.skipAccounts]
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind, AccountView.nextCursor_exact]
    exact ih _ (r - 1) hsub

open LeanSVM LeanSVM.Verify in
private theorem parse2_spec (input : Ptr) (s s' : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok r s') :
    s' = s ∧ r.1 = Input.firstAccount input ∧
      AccountView.nextCursor (Input.firstAccount input) s = .ok r.2.1 s := by
  unfold Input.parse2 Input.numAccounts at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨n, s1, hn, h⟩
  rw [rawLoadU64_ok_iff] at hn
  obtain ⟨rfl, hs1⟩ := hn
  rw [hs1] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq
  rw [hs2] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨acc1, s3, hacc1, h⟩
  have hs3 : s3 = s := by
    rw [AccountView.nextCursor_exact] at hacc1
    cases hacc1; rfl
  rw [hs3] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after1, s4, hafter1, h⟩
  have hs4 : s4 = s := by
    rw [AccountView.nextCursor_exact] at hafter1
    cases hafter1; rfl
  rw [hs4] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨after, s5, hafter, h⟩
  have hs5 : s5 = s := Input.skipAccounts_preserves_state _ _ _ _ _ hafter
  rw [hs5] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨ixLen, s6, hixLen, h⟩
  rw [rawLoadU64_ok_iff] at hixLen
  obtain ⟨-, hs6⟩ := hixLen
  rw [hs6] at h
  cases h
  refine ⟨rfl, rfl, ?_⟩
  rw [hs3] at hacc1
  exact hacc1

open LeanSVM LeanSVM.Verify in
private theorem parse2_err {input c : UInt64} {s s' : SvmState}
    (h : Input.parse2 input s = .err c s') : c = Err.notEnoughAccountKeys := by
  unfold Input.parse2 Input.numAccounts at h
  rcases bind_err h with h | ⟨n, s1, hn, h⟩
  · exact (rawLoadU64_never_err h).elim
  rw [rawLoadU64_ok_iff] at hn
  obtain ⟨rfl, hs1⟩ := hn
  rw [hs1] at h
  rcases bind_err h with h | ⟨_, s2, hreq, h⟩
  · exact require_err h
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq
  rw [hs2] at h
  dsimp only at h
  rcases bind_err h with h | ⟨acc1, s3, hacc1, h⟩
  · rw [AccountView.nextCursor_exact] at h; cases h
  have hs3 : s3 = s := by
    rw [AccountView.nextCursor_exact] at hacc1
    cases hacc1; rfl
  rw [hs3] at h
  rcases bind_err h with h | ⟨after1, s4, hafter1, h⟩
  · rw [AccountView.nextCursor_exact] at h; cases h
  have hs4 : s4 = s := by
    rw [AccountView.nextCursor_exact] at hafter1
    cases hafter1; rfl
  rw [hs4] at h
  rcases bind_err h with h | ⟨after, s5, hafter, h⟩
  · obtain ⟨p, hp⟩ := skipAccounts_ok after1 (s.readU64 input - 2) s
    rw [hp] at h; cases h
  have hs5 : s5 = s := Input.skipAccounts_preserves_state _ _ _ _ _ hafter
  rw [hs5] at h
  rcases bind_err h with h | ⟨ixLen, s6, hixLen, h⟩
  · exact (rawLoadU64_never_err h).elim
  cases h

open LeanSVM LeanSVM.Verify in
private theorem reserve_err_ne {budget perRequest reserved expected sequence amount c : UInt64}
    {s s' : SvmState}
    (h : Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount s =
      .err c s') : c ≠ 0 := by
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h; decide
  split at h
  · cases h; decide
  split at h
  · cases h; decide
  split at h
  · cases h; decide
  cases h

open LeanSVM LeanSVM.Verify in
private theorem initializeQuota_err_ne {quota authority : AccountView}
    {budget perRequest c : UInt64} {s s' : SvmState}
    (h : Foundra.SpendQuota.initializeQuota quota authority budget perRequest s =
      .err c s') : c ≠ 0 := by
  unfold Foundra.SpendQuota.initializeQuota at h
  rcases bind_err h with h | ⟨_, s1, _, h⟩
  · rw [requireSigner_err h]; decide
  rcases bind_err h with h | ⟨version, s2, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s3, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨_, s4, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨_, s5, _, h⟩
  · exact (pubkeyCopy_never_err h).elim
  rcases bind_err h with h | ⟨_, s6, _, h⟩
  · exact (writeDataU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s7, _, h⟩
  · exact (writeDataU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s8, _, h⟩
  · exact (writeDataU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s9, _, h⟩
  · exact (writeDataU64_never_err h).elim
  exact (writeDataU64_never_err h).elim

open LeanSVM LeanSVM.Verify in
private theorem reserveQuota_err_ne {quota authority : AccountView}
    {sequence amount c : UInt64} {s s' : SvmState}
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount s =
      .err c s') : c ≠ 0 := by
  unfold Foundra.SpendQuota.reserveQuota at h
  rcases bind_err h with h | ⟨version, s1, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s2, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨_, s3, _, h⟩
  · rw [requireKeyEq_err h]; decide
  rcases bind_err h with h | ⟨budget, s4, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨perRequest, s5, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨reserved, s6, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨expected, s7, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨⟨total, following⟩, s8, _, h⟩
  · exact reserve_err_ne h
  rcases bind_err h with h | ⟨_, s9, _, h⟩
  · exact (writeDataU64_never_err h).elim
  exact (writeDataU64_never_err h).elim

open LeanSVM LeanSVM.Verify in
private theorem entrypoint_err_ne {input c : UInt64} {s s' : SvmState}
    (h : Foundra.SpendQuota.entrypoint input s = .err c s') : c ≠ 0 := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts at h
  rcases bind_err h with h | ⟨count, s1, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s2, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨⟨quota, authority, ix, programId⟩, s3, _, h⟩
  · rw [parse2_err h]; decide
  dsimp only at h
  rcases bind_err h with h | ⟨_, s4, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨_, s5, _, h⟩
  · rw [requireNonDup_err h]; decide
  rcases bind_err h with h | ⟨_, s6, _, h⟩
  · rw [requireNonDup_err h]; decide
  rcases bind_err h with h | ⟨_, s7, _, h⟩
  · rw [requireWritable_err h]; decide
  rcases bind_err h with h | ⟨_, s8, _, h⟩
  · rw [requireSigner_err h]; decide
  rcases bind_err h with h | ⟨_, s9, _, h⟩
  · rw [requireKeyEq_err h]; decide
  rcases bind_err h with h | ⟨size, s10, _, h⟩
  · exact (rawLoadU64_never_err h).elim
  rcases bind_err h with h | ⟨_, s11, _, h⟩
  · rw [require_err h]; decide
  rcases bind_err h with h | ⟨operation, s12, _, h⟩
  · exact (loadU64_never_err h).elim
  rcases bind_err h with h | ⟨first, s13, _, h⟩
  · exact (loadU64_never_err h).elim
  rcases bind_err h with h | ⟨second, s14, _, h⟩
  · exact (loadU64_never_err h).elim
  by_cases hop : operation = 1
  · simp only [hop, beq_self_eq_true, ↓reduceIte] at h
    exact initializeQuota_err_ne h
  have hb1 : (operation == 1) = false := beq_false_of_ne hop
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hop : operation = 2
  · simp only [hop, beq_self_eq_true, ↓reduceIte] at h
    exact reserveQuota_err_ne h
  have hb2 : (operation == 2) = false := beq_false_of_ne hop
  simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
  cases h
  decide

open LeanSVM LeanSVM.Verify in
private theorem entrypoint_dispatch (input : Ptr) (state result : SvmState)
    (accepted : SolanaM.runEntry (Foundra.SpendQuota.entrypoint input) state =
      (0, result)) :
    ∃ authority first second,
      AccountView.nextCursor (Input.firstAccount input) state = .ok authority state ∧
      state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      (Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
          first second state = .ok () result ∨
        Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
          first second state = .ok () result) := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases he : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      rw [he] at accepted
      cases accepted
      cases u
      simp
    | err c s' =>
      rw [he] at accepted
      have hc : c = 0 := congrArg Prod.fst accepted
      exact (entrypoint_err_ne he hc).elim
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨count, s1, hcount, hok⟩
  rw [rawLoadU64_ok_iff] at hcount
  obtain ⟨-, hs1⟩ := hcount
  rw [hs1] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s2, hreq, hok⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq
  rw [hs2] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with
    ⟨⟨quota, authority, ix, programId⟩, s3, hparse, hok⟩
  obtain ⟨hs3, hquota, hnext⟩ := parse2_spec input state s3 _ hparse
  rw [hs3] at hok
  dsimp only at hquota
  subst hquota
  dsimp only at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s4, hreq, hok⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs4⟩ := hreq
  rw [hs4] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s5, hnd, hok⟩
  obtain ⟨-, hs5⟩ := (requireNonDup_ok_iff _ _ _ _).mp hnd
  rw [hs5] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s6, hnd, hok⟩
  obtain ⟨-, hs6⟩ := (requireNonDup_ok_iff _ _ _ _).mp hnd
  rw [hs6] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s7, hwr, hok⟩
  obtain ⟨-, hs7⟩ := (requireWritable_ok_iff _ _ _ _).mp hwr
  rw [hs7] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s8, hsign, hok⟩
  obtain ⟨hsigner, hs8⟩ := (requireSigner_ok_iff _ _ _ _).mp hsign
  rw [hs8] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s9, hkey, hok⟩
  obtain ⟨-, hs9⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hkey
  rw [hs9] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨size, s10, hsize, hok⟩
  have hs10 : s10 = state := by
    unfold AccountView.dataLen at hsize
    rw [rawLoadU64_ok_iff] at hsize
    exact hsize.2
  rw [hs10] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s11, hreq, hok⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs11⟩ := hreq
  rw [hs11] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨operation, s12, hop, hok⟩
  rw [loadU64_ok_iff] at hop
  obtain ⟨-, hs12⟩ := hop
  rw [hs12] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨first, s13, hfirst, hok⟩
  rw [loadU64_ok_iff] at hfirst
  obtain ⟨-, hs13⟩ := hfirst
  rw [hs13] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨second, s14, hsecond, hok⟩
  rw [loadU64_ok_iff] at hsecond
  obtain ⟨-, hs14⟩ := hsecond
  rw [hs14] at hok
  refine ⟨authority, first, second, hnext, hsigner, ?_⟩
  by_cases hop : operation = 1
  · simp only [hop, beq_self_eq_true, ↓reduceIte] at hok
    exact Or.inl hok
  have hb1 : (operation == 1) = false := beq_false_of_ne hop
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hop : operation = 2
  · simp only [hop, beq_self_eq_true, ↓reduceIte] at hok
    exact Or.inr hok
  have hb2 : (operation == 2) = false := beq_false_of_ne hop
  simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hok
  cases hok

open LeanSVM LeanSVM.Verify in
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

open LeanSVM LeanSVM.Verify in
private theorem write_frame (s : SvmState) (base addr : UInt64) (off v : UInt64)
    (fits : base.toNat + 72 ≤ 2 ^ 64) (hoff : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (s.writeU64 (base + off) v).mem addr = s.mem addr := by
  have hbase : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply mem_writeU64_outside_nat
  · rw [hbase]; omega
  · rw [hbase]
    rcases outside with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

open LeanSVM LeanSVM.Verify in
private theorem writeData_frame (s : SvmState) (quota addr : UInt64) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (s' : SvmState) (h : AccountView.writeDataU64 quota off v s = .ok () s') :
    s'.mem addr = s.mem addr := by
  unfold AccountView.writeDataU64 rawStoreU64 at h
  cases h
  have e : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  rw [e]
  exact write_frame s _ addr off v fits hoff outside

open LeanSVM LeanSVM.Verify in
private theorem pubkeyCopy_frame (s : SvmState) (quota addr src : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (s' : SvmState)
    (h : pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
      src s = .ok () s') :
    s'.mem addr = s.mem addr := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨w0, s1, hload, h⟩
  rw [rawLoadU64_ok_iff] at hload
  obtain ⟨-, hs1⟩ := hload
  rw [hs1] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hstore, h⟩
  unfold rawStoreU64 at hstore
  cases hstore
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨w1, s3, hload, h⟩
  rw [rawLoadU64_ok_iff] at hload
  obtain ⟨-, hs3⟩ := hload
  rw [hs3] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, hstore, h⟩
  unfold rawStoreU64 at hstore
  cases hstore
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨w2, s5, hload, h⟩
  rw [rawLoadU64_ok_iff] at hload
  obtain ⟨-, hs5⟩ := hload
  rw [hs5] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s6, hstore, h⟩
  unfold rawStoreU64 at hstore
  cases hstore
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨w3, s7, hload, h⟩
  rw [rawLoadU64_ok_iff] at hload
  obtain ⟨-, hs7⟩ := hload
  rw [hs7] at h
  unfold rawStoreU64 at h
  cases h
  -- four writes at base+8, base+16, base+24, base+32
  have e8 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset =
      AccountView.dataPtr quota + 8 := rfl
  have e16 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 8 =
      AccountView.dataPtr quota + 16 := by
    show AccountView.dataPtr quota + 8 + 8 = AccountView.dataPtr quota + 16
    simp [UInt64.add_assoc]
  have e24 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 16 =
      AccountView.dataPtr quota + 24 := by
    show AccountView.dataPtr quota + 8 + 16 = AccountView.dataPtr quota + 24
    simp [UInt64.add_assoc]
  have e32 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 24 =
      AccountView.dataPtr quota + 32 := by
    show AccountView.dataPtr quota + 8 + 24 = AccountView.dataPtr quota + 32
    simp [UInt64.add_assoc]
  rw [e32, write_frame _ _ addr 32 w3 fits (by decide) outside,
    e24, write_frame _ _ addr 24 w2 fits (by decide) outside,
    e16, write_frame _ _ addr 16 w1 fits (by decide) outside,
    e8, write_frame _ _ addr 8 w0 fits (by decide) outside]

open LeanSVM LeanSVM.Verify in
private theorem initializeQuota_frame (quota authority : AccountView)
    (budget perRequest : UInt64) (state result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.initializeQuota quota authority budget perRequest state =
      .ok () result) :
    result.mem addr = state.mem addr := by
  unfold Foundra.SpendQuota.initializeQuota at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hsign, h⟩
  obtain ⟨-, hs1⟩ := (requireSigner_ok_iff _ _ _ _).mp hsign
  rw [hs1] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨version, s2, hversion, h⟩
  have hs2 : s2 = state := by
    unfold AccountView.readDataU64 at hversion
    rw [rawLoadU64_ok_iff] at hversion
    exact hversion.2
  rw [hs2] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s3, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs3⟩ := hreq
  rw [hs3] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs4⟩ := hreq
  rw [hs4] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s5, hcopy, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s6, hw1, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s7, hw2, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s8, hw3, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s9, hw4, h⟩
  have hframe5 := writeData_frame s9 quota addr 0 1 fits (by decide) outside result h
  have hframe4 := writeData_frame s8 quota addr
    Foundra.SpendQuota.sequenceOffset 1 fits (by decide) outside s9 hw4
  have hframe3 := writeData_frame s7 quota addr
    Foundra.SpendQuota.reservedOffset 0 fits (by decide) outside s8 hw3
  have hframe2 := writeData_frame s6 quota addr
    Foundra.SpendQuota.perRequestOffset perRequest fits (by decide) outside s7 hw2
  have hframe1 := writeData_frame s5 quota addr
    Foundra.SpendQuota.budgetOffset budget fits (by decide) outside s6 hw1
  have hframe0 := pubkeyCopy_frame state quota addr (AccountView.keyPtr authority)
    fits outside s5 hcopy
  rw [hframe5, hframe4, hframe3, hframe2, hframe1, hframe0]

open LeanSVM LeanSVM.Verify in
private theorem reserveQuota_frame (quota authority : AccountView)
    (sequence amount : UInt64) (state result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount state =
      .ok () result) :
    result.mem addr = state.mem addr := by
  unfold Foundra.SpendQuota.reserveQuota at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨version, s1, hversion, h⟩
  have hs1 : s1 = state := by
    unfold AccountView.readDataU64 at hversion
    rw [rawLoadU64_ok_iff] at hversion
    exact hversion.2
  rw [hs1] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hreq, h⟩
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq
  rw [hs2] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s3, hkey, h⟩
  obtain ⟨-, hs3⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hkey
  rw [hs3] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨budget, s4, hload, h⟩
  have hs4 : s4 = state := by
    unfold AccountView.readDataU64 at hload
    rw [rawLoadU64_ok_iff] at hload
    exact hload.2
  rw [hs4] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨perRequest, s5, hload, h⟩
  have hs5 : s5 = state := by
    unfold AccountView.readDataU64 at hload
    rw [rawLoadU64_ok_iff] at hload
    exact hload.2
  rw [hs5] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨reserved, s6, hload, h⟩
  have hs6 : s6 = state := by
    unfold AccountView.readDataU64 at hload
    rw [rawLoadU64_ok_iff] at hload
    exact hload.2
  rw [hs6] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨expected, s7, hload, h⟩
  have hs7 : s7 = state := by
    unfold AccountView.readDataU64 at hload
    rw [rawLoadU64_ok_iff] at hload
    exact hload.2
  rw [hs7] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨total, following⟩, s8, hreserve, h⟩
  have hs8 : s8 = state :=
    (Foundra.SpendQuota.successfulReservation budget perRequest reserved expected
      sequence amount total following state s8 hreserve).2.2.2.2.2.2.2
  rw [hs8] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s9, hw1, h⟩
  have hframe2 := writeData_frame s9 quota addr
    Foundra.SpendQuota.sequenceOffset following fits (by decide) outside result h
  have hframe1 := writeData_frame state quota addr
    Foundra.SpendQuota.reservedOffset total fits (by decide) outside s9 hw1
  rw [hframe2, hframe1]

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  obtain ⟨authority, first, second, -, -, hdispatch⟩ :=
    entrypoint_dispatch input state result accepted
  show result.mem addr = state.mem addr
  rcases hdispatch with hinit | hreserve
  · exact initializeQuota_frame _ _ _ _ _ _ addr fits outside hinit
  · exact reserveQuota_frame _ _ _ _ _ _ addr fits outside hreserve
