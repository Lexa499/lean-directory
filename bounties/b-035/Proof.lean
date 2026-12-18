import LeanGuard

open LeanGuard

private theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · rename_i hle
    cases h
    exact ⟨(List.take_append_drop w bs).symm, by simp [Nat.min_eq_left hle]⟩
  · simp at h

private theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [List.length_cons, decLE, encLE]
    rw [show (b.toNat + 256 * decLE bs) % 256 = b.toNat by omega,
      show (b.toNat + 256 * decLE bs) / 256 = decLE bs by omega, ih]
    simp

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [List.length_cons, decLE, Nat.pow_succ]
    omega

private theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some] at h
    cases h
    obtain ⟨hbs, hklen⟩ := takeN_spec ht
    refine ⟨?_, ?_⟩
    · rw [hbs, ← hklen, encLE_decLE]
    · have := decLE_lt k
      rwa [hklen] at this

private theorem done_spec {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) : r = [] ∧ a = op := by
  unfold done at h
  split at h
  · rename_i hr
    cases h
    exact ⟨hr, rfl⟩
  · simp at h

private theorem decodeOptKey_spec {d r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey d = some (k, r)) :
    (k = none ∧ d = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ d = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · rename_i r'
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i r'
    cases ht : takeN 32 r' with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r''⟩ := p
      simp only [ht, Option.map_some] at h
      cases h
      obtain ⟨hr', hklen⟩ := takeN_spec ht
      exact Or.inr ⟨key, rfl, hklen, by rw [hr']⟩
  · simp at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k <;> simp only [decodeOp] at h
  · -- system
    unfold decodeSystem at h
    split at h
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, hn⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, hn, ?_⟩
        simp [encodeOp, hrEq]
    · simp at h
  · -- token
    unfold decodeToken at h
    split at h
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, ha⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, ha, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp only [hr, bind, Option.bind] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dec, r2⟩ := p2
          simp only [hr2, bind, Option.bind] at h
          obtain ⟨hr2', rfl⟩ := done_spec h
          obtain ⟨hrEq, ha⟩ := readLE_spec hr
          obtain ⟨hr1Eq, hdec⟩ := readLE_spec hr2
          subst hr2'
          simp only [List.append_nil] at hr1Eq
          refine ⟨rfl, ⟨ha, hdec⟩, ?_⟩
          simp [encodeOp, hrEq, hr1Eq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, ha⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, ha, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp only [hr, bind, Option.bind] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dec, r2⟩ := p2
          simp only [hr2, bind, Option.bind] at h
          obtain ⟨hr2', rfl⟩ := done_spec h
          obtain ⟨hrEq, ha⟩ := readLE_spec hr
          obtain ⟨hr1Eq, hdec⟩ := readLE_spec hr2
          subst hr2'
          simp only [List.append_nil] at hr1Eq
          refine ⟨rfl, ⟨ha, hdec⟩, ?_⟩
          simp [encodeOp, hrEq, hr1Eq]
    · rename_i r
      cases hr : readLE 1 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨t, r1⟩ := p
        simp only [hr, bind, Option.bind] at h
        cases hk : decodeOptKey r1 with
        | none => simp [hk] at h
        | some p2 =>
          obtain ⟨kopt, r2⟩ := p2
          simp only [hk, bind, Option.bind] at h
          obtain ⟨hr2', rfl⟩ := done_spec h
          obtain ⟨hrEq, ht⟩ := readLE_spec hr
          subst hr2'
          rcases decodeOptKey_spec hk with ⟨rfl, hr1Eq⟩ | ⟨key, rfl, hklen, hr1Eq⟩
          · refine ⟨rfl, ⟨ht, fun key hkey => by simp at hkey⟩, ?_⟩
            simp [encodeOp, hrEq, hr1Eq]
          · refine ⟨rfl, ⟨ht, fun key' hkey => by cases hkey; exact hklen⟩, ?_⟩
            simp [encodeOp, hrEq, hr1Eq]
    · rename_i r
      obtain ⟨hr', rfl⟩ := done_spec h
      subst hr'
      exact ⟨rfl, trivial, rfl⟩
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, ha⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, ha, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp only [hr, bind, Option.bind] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dec, r2⟩ := p2
          simp only [hr2, bind, Option.bind] at h
          obtain ⟨hr2', rfl⟩ := done_spec h
          obtain ⟨hrEq, ha⟩ := readLE_spec hr
          obtain ⟨hr1Eq, hdec⟩ := readLE_spec hr2
          subst hr2'
          simp only [List.append_nil] at hr1Eq
          refine ⟨rfl, ⟨ha, hdec⟩, ?_⟩
          simp [encodeOp, hrEq, hr1Eq]
    · simp at h
  · -- computeBudget
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      cases hr : readLE 4 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨u, r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, hu⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, hu, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases hr : readLE 8 r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨p', r'⟩ := p
        simp only [hr, bind, Option.bind] at h
        obtain ⟨hr', rfl⟩ := done_spec h
        obtain ⟨hrEq, hp⟩ := readLE_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, hp, ?_⟩
        simp [encodeOp, hrEq]
    · simp at h
  · -- escrow
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold decodeEsc at he
    split at he
    · rename_i r
      cases hr : takeN 284 r with
      | none => simp [hr] at he
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at he
        obtain ⟨hr', rfl⟩ := done_spec he
        obtain ⟨hrEq, halen⟩ := takeN_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, halen, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases hr : takeN 32 r with
      | none => simp [hr] at he
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at he
        obtain ⟨hr', rfl⟩ := done_spec he
        obtain ⟨hrEq, halen⟩ := takeN_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, halen, ?_⟩
        simp [encodeOp, hrEq]
    · rename_i r
      cases h1 : takeN 32 r with
      | none => simp [h1] at he
      | some p1 =>
        obtain ⟨ph, r1⟩ := p1
        simp only [h1, bind, Option.bind] at he
        cases h2 : takeN 32 r1 with
        | none => simp [h2] at he
        | some p2 =>
          obtain ⟨pay, r2⟩ := p2
          simp only [h2, bind, Option.bind] at he
          cases h3 : takeN 32 r2 with
          | none => simp [h3] at he
          | some p3 =>
            obtain ⟨salt, r3⟩ := p3
            simp only [h3, bind, Option.bind] at he
            cases h4 : readLE 4 r3 with
            | none => simp [h4] at he
            | some p4 =>
              obtain ⟨n, r4⟩ := p4
              simp only [h4, bind, Option.bind] at he
              cases h5 : takeN n r4 with
              | none => simp [h5] at he
              | some p5 =>
                obtain ⟨proof, r5⟩ := p5
                simp only [h5, bind, Option.bind] at he
                cases h6 : takeN 105 r5 with
                | none => simp [h6] at he
                | some p6 =>
                  obtain ⟨pv, r6⟩ := p6
                  simp only [h6, bind, Option.bind] at he
                  obtain ⟨hr6, rfl⟩ := done_spec he
                  obtain ⟨e1, l1⟩ := takeN_spec h1
                  obtain ⟨e2, l2⟩ := takeN_spec h2
                  obtain ⟨e3, l3⟩ := takeN_spec h3
                  obtain ⟨e4, hn⟩ := readLE_spec h4
                  obtain ⟨e5, l5⟩ := takeN_spec h5
                  obtain ⟨e6, l6⟩ := takeN_spec h6
                  subst hr6
                  simp only [List.append_nil] at e6
                  refine ⟨rfl, ⟨l1, l2, l3, ?_, l6⟩, ?_⟩
                  · rw [l5]; exact hn
                  · simp [encodeOp, e1, e2, e3, e4, e5, e6, l5]
    · cases he
      exact ⟨rfl, trivial, rfl⟩
    · cases he
      exact ⟨rfl, trivial, rfl⟩
    · rename_i r
      cases hr : takeN 32 r with
      | none => simp [hr] at he
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hr, bind, Option.bind] at he
        obtain ⟨hr', rfl⟩ := done_spec he
        obtain ⟨hrEq, halen⟩ := takeN_spec hr
        subst hr'
        simp only [List.append_nil] at hrEq
        refine ⟨rfl, halen, ?_⟩
        simp [encodeOp, hrEq]
    · simp at he
  · -- ata
    unfold decodeAta at h
    split at h
    · cases h
      exact ⟨rfl, trivial, rfl⟩
    · simp at h
  · -- memo
    cases h
    exact ⟨rfl, trivial, rfl⟩
