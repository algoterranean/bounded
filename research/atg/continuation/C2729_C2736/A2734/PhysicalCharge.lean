import BranchHistory
namespace ATG.PaperII.FixedMachine2734
open PCMEnum PCMNativeCert PCMClocked ConePack ThresholdPad2726
open PCMCheckerWord (encodeCert decodeCert)

theorem field_paid (L:List Word)(w:Word)(hm:w∈L):w.length≤(encode L).length := by
  induction L with
  | nil=>simp at hm
  | cons a L ih=>
    rw [encode_cons_length]
    rcases List.mem_cons.mp hm with h|h
    · subst a;omega
    · have := ih h;omega

theorem decode_time_paid (wire:Word)(cert:Cert)(h:decodeCert wire=some cert):
    cert.time.length≤wire.length := by
  unfold decodeCert at h
  cases hd:decode wire with
  | none=>simp [hd,Bind.bind,Option.bind] at h
  | some L=>
    cases L with
    | nil=>simp [hd,Bind.bind,Option.bind] at h
    | cons t L=>
      cases L with
      | nil=>simp [hd,Bind.bind,Option.bind] at h
      | cons d L=>
        cases L with
        | nil=>simp [hd,Bind.bind,Option.bind] at h
        | cons z L=>
          cases L with
          | nil=>simp [hd,Bind.bind,Option.bind] at h
          | cons cw L=>
            cases L with
            | cons a L=>simp [hd,Bind.bind,Option.bind] at h
            | nil=>
              cases hc:decode cw with
              | none=>simp [hd,hc,Bind.bind,Option.bind] at h
              | some clock=>
                have he:({time:=t,degree:=d,trace:=z,clock:=clock}:Cert)=cert:=by
                  simpa [hd,hc,Bind.bind,Option.bind] using h
                subst cert
                have hp:=field_paid [t,d,z,cw] t (by simp)
                rw [decode_sound _ _ hd] at hp
                exact hp

theorem accepted_time_paid (r:Routine)(f:Word)(c:Cert)
    (h:decisionCert r f c=some true):
    f.length≤c.time.length := by
  unfold decisionCert at h
  split at h
  · simp at h
  · cases he:fullLast .decision r.code f r.degree c with
    | none=>simp [he,Bind.bind,Option.bind] at h
    | some pair=>
      have hc:exactClock f r.degree c=true:=by
        unfold fullLast at he
        split at he
        · assumption
        · simp at he
      obtain ⟨_,hd,ht⟩:=exactClock_sound hc
      change c.time.length=(f.length+1)^r.degree at ht
      rw [ht]
      have hle: (f.length+1)^1≤(f.length+1)^r.degree :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simp at hle
      omega

/-- The proof record physically pays even a parameter not read by the
checker: exact full clock unary time alone is at least input length. -/
theorem accepted_record_pays_parameter (r:Routine)(p F w:Word)
    (h:accepts r p F w=true):p.length≤w.length := by
  unfold accepts at h
  cases hd:decode w with
  | none=>simp [hd,Bind.bind,Option.bind] at h
  | some L=>
    cases L with
    | nil=>simp [hd,Bind.bind,Option.bind] at h
    | cons q L=>
      cases L with
      | nil=>simp [hd,Bind.bind,Option.bind] at h
      | cons c L=>
        cases L with
        | cons a L=>simp [hd,Bind.bind,Option.bind] at h
        | nil=>
          cases hc:decodeCert c with
          | none=>simp [hd,hc,Bind.bind,Option.bind] at h
          | some cert=>
            cases ha:decisionCert r (input p F q) cert with
            | none=>simp [hd,hc,ha,Bind.bind,Option.bind] at h
            | some b=>
              have hb:b=true:=by simpa [hd,hc,ha,Bind.bind,Option.bind] using h
              subst b
              have h1:=accepted_time_paid _ _ _ ha
              have h2:=decode_time_paid _ _ hc
              have h3:=field_paid [q,c] c (by simp)
              rw [decode_sound _ _ hd] at h3
              rw [input_length] at h1
              omega

theorem tiny_unsat:Unsat (encodeCNF [[]]) := by
  intro w
  cases hw:RawParser.verify (encodeCNF [[]]) w
  · rfl
  · obtain ⟨a,_,g,hg,hv⟩:=(RawParser.verify_iff _ _).mp hw
    have he:g=[[]]:=RawParser.formula_encoding_injective hg
    rw [he,emptyClause_semantic_reject] at hv
    contradiction

theorem raw_only_bounds_parameter (r:Routine)(p:Word)(K:Nat)
    (complete:∀ f:CNF,Unsat (encodeCNF f)→∃ w,accepts r p (encodeCNF f) w=true ∧
       w.length≤((encodeCNF f).length+2)^K):
    p.length≤9^K := by
  obtain ⟨w,hw,hb⟩:=complete [[]] tiny_unsat
  have he:(encodeCNF ([[]]:CNF)).length=7:=by decide
  rw [he] at hb
  exact Nat.le_trans (accepted_record_pays_parameter _ _ _ _ hw) hb

#print axioms field_paid
#print axioms decode_time_paid
#print axioms accepted_time_paid
#print axioms accepted_record_pays_parameter
#print axioms tiny_unsat
#print axioms raw_only_bounds_parameter
end ATG.PaperII.FixedMachine2734
