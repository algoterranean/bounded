import PaperIIPCMDynamicMemberBatch
set_option maxHeartbeats 300000
namespace ATG.PaperII.PCMDynamicMemberBatch
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordTapeStep
open PCMDynamicPayloadFields PCMNativeCert PCMClocked PCMClockedChecker
open PCMEnum PCMChecker PCMCheckerWord ConePack PCMPermitTableAlgebra

theorem aux_present (r i:Nat)(cs:List Cert):
    (memberAux r i cs).isSome=true ↔
      ∀ j (hj:j<cs.length),(decisionCert (specAt r).1 (PCMBatch.unaryInput (i+j)) cs[j]).isSome=true :=by
  induction cs generalizing i with
  | nil=>simp [memberAux]
  | cons c cs ih=>
    cases h:decisionCert (specAt r).1 (PCMBatch.unaryInput i) c with
    | none=>
      constructor
      · simp [memberAux,h,Bind.bind,Option.bind]
      · intro hh
        have he:=hh 0 (by simp)
        simp [h] at he
    | some b=>
      have he:(memberAux r i (c::cs)).isSome=(memberAux r (i+1) cs).isSome:=by
        cases hh:memberAux r (i+1) cs <;> simp [memberAux,h,hh,Bind.bind,Option.bind]
      rw [he,ih]
      constructor
      · intro hall j hj
        cases j with
        | zero=>simp [h]
        | succ j=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hall j (by simpa using hj)
      · intro hall j hj
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hall (j+1) (by simpa using hj)

theorem batch_present (r m:Nat)(cs:List Cert):
    (memberBatch r m cs).isSome=true ↔
      cs.length=m+1 ∧ ∀ j (hj:j<cs.length),
      (decisionCert (specAt r).1 (PCMBatch.unaryInput j) cs[j]).isSome=true :=by
  by_cases hl:cs.length=m+1
  · simp [memberBatch,hl,aux_present]
  · simp [memberBatch,hl]

theorem memberGate_exact (r m:Nat)(F:Word)(p:Payload):
    memberGate (input r m F (encodePayload p))=
      (memberBatch p.ordinal.length m p.members).isSome :=by
  apply Bool.eq_iff_iff.mpr
  rw [memberGate,Bool.and_eq_true,lengthW_exact,allOf_exact,batch_present]
  have hM:parameter (input r m F (encodePayload p))=List.replicate m true:=(fields_exact _ _ _ _).2.1
  have hL:(actualLength (input r m F (encodePayload p))).length=p.members.length:=by
    simp [actualLength,PCMListCountFull.listLength,(payload_fields _ _ _ _).2.1,decode_complete]
  have hE:(expectedLength (input r m F (encodePayload p))).length=m+1:=by simp [expectedLength,hM]
  rw [hL,hE,hM,List.length_replicate]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro j hj
    have hh:=h j (by omega)
    rw [id_eq,localValid_exact _ _ _ _ _ hj] at hh
    exact hh
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro j hj
    have hj':j<p.members.length:=by omega
    rw [id_eq,localValid_exact _ _ _ _ _ hj']
    exact h j hj'

theorem memberTable_exact (r m:Nat)(F:Word)(p:Payload)(bs:List Bool)
    (hb:memberBatch p.ordinal.length m p.members=some bs):
    memberTable (input r m F (encodePayload p))=encode (bs.map (fun b=>[b])) :=by
  have hp: (memberBatch p.ordinal.length m p.members).isSome=true:=by simp [hb]
  obtain ⟨hl,hvalid⟩:=(batch_present _ _ _).mp hp
  have ha:memberAux p.ordinal.length 0 p.members=some bs:=by
    simpa [memberBatch,hl] using hb
  obtain ⟨hbl,hbval⟩:=memberAux_sound _ _ _ _ ha
  have hM:parameter (input r m F (encodePayload p))=List.replicate m true:=(fields_exact _ _ _ _).2.1
  rw [memberTable,boolTable_exact,hM,List.length_replicate]
  apply congrArg encode
  apply List.ext_getElem
  · simp [hbl,hl]
  · intro j hj hj'
    simp only [List.length_map,List.length_range] at hj
    have hj0:j<p.members.length:=by omega
    have hh:=hvalid j hj0
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp hh
    have hs:S p.ordinal.length j=v:=decisionCert_sound hv
    have hbs:bs[j]?=some (S p.ordinal.length j):=by simpa using hbval j hj0
    simp only [List.getElem_map,List.getElem_range,id_eq,localBit_exact _ _ _ _ _ hj0,hv]
    have hget:bs[j]=S p.ordinal.length j:=by
      have hidx:j<bs.length:=by omega
      rw [List.getElem?_eq_getElem hidx] at hbs
      exact Option.some.inj hbs
    rw [hget,hs]
    cases v <;> rfl

#print axioms aux_present
#print axioms batch_present
#print axioms memberGate_exact
#print axioms memberTable_exact
end ATG.PaperII.PCMDynamicMemberBatch
