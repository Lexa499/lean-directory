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

private theorem decCompact_canonical {b r : Bytes} {n : Nat} (h : decCompact b = some (n, r)) :
    b = encCompact n ++ r := by
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, r'⟩⟩⟩
  · simp [decCompact] at h
  · simp only [decCompact] at h
    split at h
    · rename_i hb0
      cases h
      have hb0' : b0.toNat < 128 := hb0
      simp [encCompact, hb0']
    · simp at h
  · simp only [decCompact] at h
    split at h
    · rename_i hb0
      cases h
      have hb0' : b0.toNat < 128 := hb0
      simp [encCompact, hb0']
    · rename_i hb0
      split at h
      · rename_i hb1
        split at h
        · simp at h
        · rename_i hb1ne
          cases h
          have hb0' : 128 ≤ b0.toNat := by
            have : ¬ b0.toNat < 128 := hb0
            omega
          have hb0'' : b0.toNat < 256 := UInt8.toNat_lt b0
          have hb1' : b1.toNat < 128 := hb1
          have hb1'' : 0 < b1.toNat := by
            have hne : b1.toNat ≠ 0 := fun hh =>
              hb1ne (UInt8.toNat_inj.mp (by simp [hh]))
            omega
          simp only [encCompact]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            show (b0.toNat - 128 + 128 * b1.toNat) % 128 + 128 = b0.toNat by omega,
            show (b0.toNat - 128 + 128 * b1.toNat) / 128 = b1.toNat by omega]
          simp
      · simp at h
  · simp only [decCompact] at h
    split at h
    · rename_i hb0
      cases h
      have hb0' : b0.toNat < 128 := hb0
      simp [encCompact, hb0']
    · rename_i hb0
      split at h
      · rename_i hb1
        split at h
        · simp at h
        · rename_i hb1ne
          cases h
          have hb0' : 128 ≤ b0.toNat := by
            have : ¬ b0.toNat < 128 := hb0
            omega
          have hb0'' : b0.toNat < 256 := UInt8.toNat_lt b0
          have hb1' : b1.toNat < 128 := hb1
          have hb1'' : 0 < b1.toNat := by
            have hne : b1.toNat ≠ 0 := fun hh =>
              hb1ne (UInt8.toNat_inj.mp (by simp [hh]))
            omega
          simp only [encCompact]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            show (b0.toNat - 128 + 128 * b1.toNat) % 128 + 128 = b0.toNat by omega,
            show (b0.toNat - 128 + 128 * b1.toNat) / 128 = b1.toNat by omega]
          simp
      · rename_i hb1
        split at h
        · simp at h
        · rename_i hb2
          cases h
          have hb0' : 128 ≤ b0.toNat := by
            have : ¬ b0.toNat < 128 := hb0
            omega
          have hb0'' : b0.toNat < 256 := UInt8.toNat_lt b0
          have hb1' : 128 ≤ b1.toNat := by
            have : ¬ b1.toNat < 128 := hb1
            omega
          have hb1'' : b1.toNat < 256 := UInt8.toNat_lt b1
          have hb2' : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
            have h0 : b2 ≠ 0 := fun hh => hb2 (Or.inl hh)
            have h3 : ¬ b2.toNat > 3 := fun hh => hb2 (Or.inr hh)
            have h0' : b2.toNat ≠ 0 := fun hh =>
              h0 (UInt8.toNat_inj.mp (by simp [hh]))
            omega
          simp only [encCompact]
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            show (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) % 128 + 128
              = b0.toNat by omega,
            show (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) / 128 % 128 + 128
              = b1.toNat by omega,
            show (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) / 16384
              = b2.toNat by omega]
          simp

private theorem readKeys_spec {n : Nat} : ∀ {r : Bytes} {ks : List Pubkey} {rest : Bytes},
    readKeys n r = some (ks, rest) → r = ks.flatten ++ rest ∧ ks.length = n := by
  induction n with
  | zero =>
    intro r ks rest h
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro r ks rest h
    simp only [readKeys] at h
    cases ht : takeN 32 r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      simp only [ht, bind, Option.bind] at h
      cases hk : readKeys n r1 with
      | none => simp [hk] at h
      | some p2 =>
        obtain ⟨ks', rest'⟩ := p2
        simp only [hk, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr, _⟩ := takeN_spec ht
        obtain ⟨hr1, hlen⟩ := ih hk
        refine ⟨?_, by simp [hlen]⟩
        rw [hr, hr1]
        simp [List.append_assoc]

private def encIxC (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private theorem map_ofNat_toNat (as : Bytes) : (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem readIx_spec {r rest : Bytes} {ix : CIx} (h : readIx r = some (ix, rest)) :
    r = encIxC ix ++ rest := by
  unfold readIx at h
  cases h1 : readLE 1 r with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨prog, r1⟩ := p1
    simp only [h1, bind, Option.bind] at h
    cases h2 : decCompact r1 with
    | none => simp [h2] at h
    | some p2 =>
      obtain ⟨na, r2⟩ := p2
      simp only [h2, bind, Option.bind] at h
      cases h3 : takeN na r2 with
      | none => simp [h3] at h
      | some p3 =>
        obtain ⟨as, r3⟩ := p3
        simp only [h3, bind, Option.bind] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some p4 =>
          obtain ⟨nd, r4⟩ := p4
          simp only [h4, bind, Option.bind] at h
          cases h5 : takeN nd r4 with
          | none => simp [h5] at h
          | some p5 =>
            obtain ⟨data, rest'⟩ := p5
            simp only [h5, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨e1, -⟩ := readLE_spec h1
            have e2 := decCompact_canonical h2
            obtain ⟨e3, l3⟩ := takeN_spec h3
            have e4 := decCompact_canonical h4
            obtain ⟨e5, l5⟩ := takeN_spec h5
            rw [e1, e2, e3, e4, e5]
            simp [encIxC, l3, l5, ← List.map_map, map_ofNat_toNat, List.append_assoc]

private theorem readIxs_spec {n : Nat} : ∀ {r : Bytes} {ixs : List CIx} {rest : Bytes},
    readIxs n r = some (ixs, rest) → r = (ixs.map encIxC).flatten ++ rest ∧ ixs.length = n := by
  induction n with
  | zero =>
    intro r ixs rest h
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro r ixs rest h
    simp only [readIxs] at h
    cases ht : readIx r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨ix, r1⟩ := p
      simp only [ht, bind, Option.bind] at h
      cases hk : readIxs n r1 with
      | none => simp [hk] at h
      | some p2 =>
        obtain ⟨ixs', rest'⟩ := p2
        simp only [hk, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hr := readIx_spec ht
        obtain ⟨hr1, hlen⟩ := ih hk
        refine ⟨?_, by simp [hlen]⟩
        rw [hr, hr1]
        simp [List.append_assoc]

private def encBodyC (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map encIxC).flatten

private theorem decodeBody_spec {r rest : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody r = some (hdr, keys, bh, ixs, rest)) :
    r = encBodyC hdr keys bh ixs ++ rest := by
  unfold decodeBody at h
  cases h1 : readLE 1 r with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨s, r1⟩ := p1
    simp only [h1, bind, Option.bind] at h
    cases h2 : readLE 1 r1 with
    | none => simp [h2] at h
    | some p2 =>
      obtain ⟨ros, r2⟩ := p2
      simp only [h2, bind, Option.bind] at h
      cases h3 : readLE 1 r2 with
      | none => simp [h3] at h
      | some p3 =>
        obtain ⟨rou, r3⟩ := p3
        simp only [h3, bind, Option.bind] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some p4 =>
          obtain ⟨nk, r4⟩ := p4
          simp only [h4, bind, Option.bind] at h
          cases h5 : readKeys nk r4 with
          | none => simp [h5] at h
          | some p5 =>
            obtain ⟨keys', r5⟩ := p5
            simp only [h5, bind, Option.bind] at h
            cases h6 : takeN 32 r5 with
            | none => simp [h6] at h
            | some p6 =>
              obtain ⟨bh', r6⟩ := p6
              simp only [h6, bind, Option.bind] at h
              cases h7 : decCompact r6 with
              | none => simp [h7] at h
              | some p7 =>
                obtain ⟨ni, r7⟩ := p7
                simp only [h7, bind, Option.bind] at h
                cases h8 : readIxs ni r7 with
                | none => simp [h8] at h
                | some p8 =>
                  obtain ⟨ixs', rest'⟩ := p8
                  simp only [h8, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  obtain ⟨e1, -⟩ := readLE_spec h1
                  obtain ⟨e2, -⟩ := readLE_spec h2
                  obtain ⟨e3, -⟩ := readLE_spec h3
                  have e4 := decCompact_canonical h4
                  obtain ⟨e5, l5⟩ := readKeys_spec h5
                  obtain ⟨e6, -⟩ := takeN_spec h6
                  have e7 := decCompact_canonical h7
                  obtain ⟨e8, l8⟩ := readIxs_spec h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  simp [encBodyC, l5, l8, List.append_assoc]

private def msgBytesC (m : Msg) : Bytes :=
  if m.versioned then 0x80 :: (encBodyC m.header m.keys m.blockhash m.ixs ++ [0])
  else encBodyC m.header m.keys m.blockhash m.ixs

private theorem lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [hd] at h
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have hcan := decCompact_canonical hd
        rw [hcan]
        simp [encCompact]
      | cons x xs => simp at h
    | succ n => simp at h

private theorem decodeMessage_spec {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = msgBytesC m := by
  rcases b with _ | ⟨b0, r⟩
  · simp [decodeMessage, bind, Except.bind] at h
  · unfold decodeMessage at h
    dsimp only at h
    split at h
    · rename_i hb0
      simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false] at h
      cases hb : decodeBody (b0 :: r) with
      | none => simp [need, hb, bind, Except.bind] at h
      | some p =>
        obtain ⟨hdr, keys, bh, ixs, rest⟩ := p
        simp only [need, hb, bind, Except.bind] at h
        split at h
        · simp at h
        · rename_i hrest
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have e := decodeBody_spec hb
          have hrest' : rest = [] := Classical.byContradiction (fun hc => hrest hc)
          rw [hrest'] at e
          simp only [List.append_nil] at e
          rw [e]
          rfl
    · rename_i hb0
      split at h
      · rename_i hb80
        subst hb80
        simp only [bind, Except.bind, pure, Except.pure, ite_true] at h
        cases hb : decodeBody r with
        | none => simp [need, hb, bind, Except.bind] at h
        | some p =>
          obtain ⟨hdr, keys, bh, ixs, rest⟩ := p
          simp only [need, hb, bind, Except.bind] at h
          cases hl : lookupsTail rest with
          | error e => simp [hl] at h
          | ok u =>
            simp only [hl, pure, Except.pure, Except.ok.injEq] at h
            subst h
            have e := decodeBody_spec hb
            have hrest := lookupsTail_spec hl
            rw [e, hrest]
            rfl
      · simp [bind, Except.bind] at h

private theorem decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs body, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧ decodeMessage body = .ok m := by
  unfold decodeTx at h
  cases hdc : decCompact b with
  | none => simp [need, hdc, bind, Except.bind] at h
  | some p =>
    obtain ⟨ns, r1⟩ := p
    simp only [need, hdc, bind, Except.bind] at h
    cases ht : takeN (64 * ns) r1 with
    | none => simp [need, ht, bind, Except.bind] at h
    | some p2 =>
      obtain ⟨sigs, body⟩ := p2
      simp only [need, ht, bind, Except.bind] at h
      cases hm : decodeMessage body with
      | error e => simp [hm] at h
      | ok m' =>
        simp only [hm] at h
        split at h
        · simp at h
        · rename_i hns
          cases h
          have hns' : ns = m.header.numSig :=
            Classical.byContradiction (fun hc => hns hc)
          have e1 := decCompact_canonical hdc
          obtain ⟨e2, l2⟩ := takeN_spec ht
          refine ⟨sigs, body, by rw [l2, hns'], ?_, hm⟩
          rw [e1, e2, hns', List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, body, l1, e1, hm1⟩ := decodeTx_spec h
  obtain ⟨sigs', body', l2, e2, hm2⟩ := decodeTx_spec h'
  have hb : body = body' := by
    rw [decodeMessage_spec hm1, decodeMessage_spec hm2]
  exact ⟨sigs, sigs', body, l1, l2, e1, by rw [e2, ← hb]⟩
