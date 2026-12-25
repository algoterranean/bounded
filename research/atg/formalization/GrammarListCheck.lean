import GrammarRecordCheck

/-! Exact arbitrary marked grammar header and rule-list semantics for
the actual parser, with each record represented by its certified fields. -/
namespace ATG.GrammarListCheck
open ATG.GrammarRecords ATG.GrammarRecordCheck

def RowsLocal (q : Nat) (body : List Bool) : List Rule → Prop
  | [] => body=[]
  | r::rs => RuleCertificate q (body.take (ruleWidth q)) r ∧
      RowsLocal q (body.drop (ruleWidth q)) rs

theorem readHeader_converse (G tail : List Bool) (q : Nat)
    (h : readHeader G=some (q,tail)) :
    G=List.replicate q true ++ false::tail := by
  induction G generalizing q tail with
  | nil => simp [readHeader] at h
  | cons b G ih =>
    cases b
    · simp [readHeader] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · cases he : readHeader G with
      | none => simp [readHeader,he] at h
      | some p =>
        obtain ⟨j,t⟩ := p
        simp [readHeader,he] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih _ _ he,List.replicate_succ]
        rfl

theorem rowsLocal_length (q : Nat) (body : List Bool) (rs : List Rule)
    (h : RowsLocal q body rs) : body.length=rs.length*ruleWidth q := by
  induction rs generalizing body with
  | nil =>
    simp only [RowsLocal] at h
    simp [h]
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := h
    have hlen : (body.take (ruleWidth q)).length=ruleWidth q := by
      cases r <;> exact hr.1
    have hw : ruleWidth q≤body.length := by
      rw [List.length_take] at hlen
      omega
    have htail := ih (body.drop (ruleWidth q)) ht
    rw [List.length_drop] at htail
    simp only [List.length_cons,Nat.succ_mul]
    omega

theorem decodeRows_iff (q m : Nat) (body : List Bool) (rs : List Rule) :
    decodeRows q m body=some rs ↔ rs.length=m ∧ RowsLocal q body rs := by
  induction m generalizing body rs with
  | zero =>
    cases rs <;> simp [decodeRows,RowsLocal]
  | succ m ih =>
    cases rs with
    | nil =>
      simp only [decodeRows,List.length_nil,Nat.zero_ne_add_one,false_and,iff_false]
      cases h : decodeRule q (body.take (ruleWidth q)) <;> simp [h]
      rename_i r
      cases hr : decodeRows q m (body.drop (ruleWidth q)) <;> simp [hr]
    | cons r rs =>
      simp only [decodeRows,RowsLocal,List.length_cons,Nat.add_left_cancel_iff]
      cases h : decodeRule q (body.take (ruleWidth q)) with
      | none =>
        simp [h,← decodeRule_certificate]
      | some r' =>
        cases ht : decodeRows q m (body.drop (ruleWidth q)) with
        | none =>
          have hn : ¬(rs.length=m ∧ RowsLocal q (body.drop (ruleWidth q)) rs) := by
            intro hh
            have he := (ih _ _).mpr hh
            rw [ht] at he
            contradiction
          simp [h,ht,← decodeRule_certificate]
          grind
        | some rs' =>
          have ht' := (ih _ _).mp ht
          simp [h,ht,← decodeRule_certificate]
          constructor
          · rintro ⟨rfl,rfl⟩
            exact ⟨ht'.1,rfl,ht'.2⟩
          · rintro ⟨hM,rfl,hR⟩
            have he := (ih _ _).mpr ⟨hM,hR⟩
            rw [ht] at he
            exact ⟨rfl,Option.some.inj he⟩

def GrammarCertificate (G : List Bool) (q : Nat) (eps : Bool) (rs : List Rule) : Prop :=
  0<q ∧ ∃ body : List Bool,
    G=List.replicate q true++false::eps::body++[true] ∧ RowsLocal q body rs ∧
    (eps=true → rs.all noStartRhs=true)

theorem decodeGrammar_certificate (G : List Bool) (q : Nat) (eps : Bool) (rs : List Rule) :
    decodeGrammar G=some (q,eps,rs) ↔ GrammarCertificate G q eps rs := by
  constructor
  · intro h
    unfold decodeGrammar at h
    cases hh : readHeader G with
    | none => simp [hh] at h
    | some p =>
      obtain ⟨z,w⟩ := p
      simp only [hh] at h
      change (if z=0 then none else
        w.head? >>= fun b =>
        if (w.drop 1).getLast? ≠ some true then none else
        decodeRows z ((w.drop 1).dropLast.length / ruleWidth z) (w.drop 1).dropLast >>= fun rr =>
          if b && !(rr.all noStartRhs) then none else some (z,b,rr)) = some (q,eps,rs) at h
      split at h
      · contradiction
      · rename_i hz
        cases he : w.head? with
        | none => simp [he] at h
        | some b =>
          simp only [he] at h
          split at h
          · contradiction
          · rename_i hm
            cases hr : decodeRows z ((w.drop 1).dropLast.length/ruleWidth z)
                (w.drop 1).dropLast with
            | none => rw [hr] at h; contradiction
            | some rr =>
              rw [hr] at h
              change (if b && !(rr.all noStartRhs) then none else some (z,b,rr))=some (q,eps,rs) at h
              split at h
              · contradiction
              · rename_i hgood
                simp only [Option.some.injEq,Prod.mk.injEq] at h
                obtain ⟨rfl,rfl,rfl⟩ := h
                refine ⟨by omega,(w.drop 1).dropLast,?_ ,(decodeRows_iff _ _ _ _).mp hr |>.2,?_⟩
                · have hw : w=b::w.drop 1 := by
                    cases w <;> simp_all
                  have ht : w.drop 1=(w.drop 1).dropLast++[true] := by
                    have hlast : (w.drop 1).getLast?=some true := not_not.mp hm
                    exact (List.dropLast_append_getLast? true (by rw [hlast]; simp)).symm
                  calc G=List.replicate z true++false::w := readHeader_converse _ _ _ hh
                    _=List.replicate z true++false::b::w.drop 1 := congrArg (fun l=>List.replicate z true++false::l) hw
                    _=List.replicate z true++false::b::((w.drop 1).dropLast++[true]) :=
                      congrArg (fun l=>List.replicate z true++false::b::l) ht
                    _=_ := by simp [List.cons_append]
                · intro hb
                  rw [hb] at hgood
                  simpa using hgood
  · rintro ⟨hq,body,rfl,hrows,he⟩
    have hheader := readHeader_exact q (eps::body++[true])
    have hlen := rowsLocal_length q body rs hrows
    have hwidth : 0<ruleWidth q := by unfold ruleWidth; omega
    have hr := (decodeRows_iff q rs.length body rs).mpr ⟨rfl,hrows⟩
    have hguard : (eps && !(rs.all noStartRhs))=false := by
      cases eps <;> simp_all
    unfold decodeGrammar
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hheader ⊢
    rw [hheader]
    have hq' : q≠0 := by omega
    simp [hq',hlen,Nat.mul_comm rs.length (ruleWidth q),Nat.mul_div_cancel_left _ hwidth,hr,hguard]
    intro hb
    simpa using he hb

#print axioms readHeader_converse
#print axioms rowsLocal_length
#print axioms decodeRows_iff
#print axioms decodeGrammar_certificate
end ATG.GrammarListCheck
