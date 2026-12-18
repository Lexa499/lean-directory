import LeanMultisig.Model.Proofs

open LeanMultisig.Model LeanMultisig.Model.Proofs

/-- Invariant carried through a run of votes: the approved and rejected
lists stay duplicate-free and disjoint, every approved key holds the vote
permission, and an approved status is only reached at threshold. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} {k : Pubkey}
    (h : proposalApprove ms q member now = .ok q') (hk : k ∈ q'.approved) :
    k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact (mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} {k : Pubkey}
    (h : proposalReject ms q member now = .ok q') (hk : k ∈ q'.approved) :
    k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now ts : Int}
    (h : proposalReject ms q member now = .ok q') :
    q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active t =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only
      split
      · intro happ; cases happ
      · intro happ; cases happ
  | _ => rw [hst] at h; cases h

private theorem vote_step_inv {ms : Multisig} {q q' : Proposal}
    {v : Bool × Pubkey × Int}
    (hInv : VoteInv ms q)
    (h : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) = .ok q') :
    VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _hthr⟩ := hInv
  cases hv : v.1 with
  | true =>
      rw [hv] at h
      simp only [↓reduceIte] at h
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2
          hndA hndR hdisj h
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        cases approve_mem h hk with
        | inl hkm =>
            subst hkm
            exact (proposalApprove_requires_vote ms q q' v.2.1 v.2.2 h).2
        | inr hkq => exact hperm k hkq
      · intro ts happ
        exact proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 ts h happ
  | false =>
      rw [hv] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2
          hndA hndR hdisj h
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        exact hperm k (reject_mem h hk)
      · intro ts happ
        exact absurd happ (reject_not_approved h)

private theorem vote_run_inv {ms : Multisig} :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      VoteInv ms p
  | [], q, p, hInv, h => by
      cases h
      exact hInv
  | v :: vs, q, p, hInv, h => by
      have h' : ((if v.1 then proposalApprove ms q v.2.1 v.2.2
                    else proposalReject ms q v.2.1 v.2.2) >>= fun q' =>
                  vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
                    if v.1 then proposalApprove ms q v.2.1 v.2.2
                    else proposalReject ms q v.2.1 v.2.2) q') = .ok p := h
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                      else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
          rw [hstep] at h'
          cases h'
      | ok q' =>
          rw [hstep] at h'
          exact vote_run_inv vs q' p (vote_step_inv hInv hstep) h'

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hInv0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' hst
    cases hst
  have hInv := vote_run_inv votes p0 p hInv0 hrun
  exact ⟨hInv.1, hInv.2.2.2.1, hInv.2.2.2.2 ts happ⟩
