import PaperIIIActualKCompactBoxes
import PaperIIIActualProfileEffectivity
import GuardedCompactBoxEnumeration
import GuardedVariableProbeCode

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATG.PaperIIICatalan
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
noncomputable section

theorem KClosedB_code_prim :
    Primrec (fun ad:Nat×Nat=>godelFull (universalClose (BGrant ad.1 ad.2))) := by
  apply (closeData_prim.comp (fullData_prim.comp godelBGrant_prim)).of_eq
  intro ad
  simp [fullData,decodeFull_godel,closeData_exact]

theorem KBoxFormula_code_prim (p:Nat) :
    Primrec (fun r:BoxCode=>godelFull (KBoxFormula p r)) := by
  have hp := (closedProbe_prim p).comp (Primrec.fst : Primrec (@Prod.fst (Nat×Nat) (Nat×Nat)))
  have hq := KClosedB_code_prim.comp (Primrec.snd : Primrec (@Prod.snd (Nat×Nat) (Nat×Nat)))
  have hl : PrimrecPred (fun r:BoxCode=>r.1.1<r.1.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hr : PrimrecPred (fun r:BoxCode=>r.2.1<r.2.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  let htail := Primrec.ite hr ((tag2_prim 4).comp hq (Primrec.const (godelFull .falsum))) (Primrec.const (godelFull .falsum))
  apply (Primrec.ite hl ((tag2_prim 4).comp hp htail) htail).of_eq
  intro r
  by_cases h1:r.1.1<r.1.2 <;> by_cases h2:r.2.1<r.2.2 <;>
    simp [KBoxFormula,firstBoxGrant,disjunction,godelFull,h1,h2,htail]

def KBoxSearch (c : Nat.Partrec.Code) (p : Nat) (r : BoxCode) (j : Nat) : Option Nat :=
  if Nat.Partrec.Code.evaln j.unpair.1 c j.unpair.2=some (godelFull (KBoxFormula p r))
  then some 0 else none

theorem KBoxSearch_prim (c : Nat.Partrec.Code) (p : Nat) : Primrec₂ (KBoxSearch c p) := by
  have h₁ : Primrec (fun x : BoxCode×Nat=>x.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun x : BoxCode×Nat=>x.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have he := Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair (Primrec.const c)).pair h₂)
  have hg := Primrec.option_some.comp ((KBoxFormula_code_prim p).comp
    (Primrec.fst : Primrec (@Prod.fst BoxCode Nat)))
  exact Primrec.ite (Primrec.eq.comp he hg) (Primrec.const _) (Primrec.const _)

theorem KBoxSearch_dom (c : Nat.Partrec.Code) (p : Nat) (r : BoxCode) :
    (Nat.rfindOpt (KBoxSearch c p r)).Dom ↔ ∃ n,godelFull (KBoxFormula p r)∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,v,hv⟩
    unfold KBoxSearch at hv
    split at hv
    · rename_i he
      exact ⟨j.unpair.2,Nat.Partrec.Code.evaln_complete.mpr ⟨j.unpair.1,he⟩⟩
    · simp at hv
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hn
    have he : Nat.Partrec.Code.evaln k c n=some (godelFull (KBoxFormula p r)) := hk
    exact ⟨Nat.pair k n,0,by simp [KBoxSearch,Nat.unpair_pair,he]⟩

def KBoxAxiomEmit (c : Nat.Partrec.Code) (p : Nat) (j : Nat) : Option Nat :=
  let r := decodeBoxIndex j.unpair.1
  if validBoxTest r=true ∧ (Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome
  then some (godelFull (KBoxFormula p r)) else none

theorem KBoxAxiomEmit_prim (c : Nat.Partrec.Code) (p : Nat) : Primrec (KBoxAxiomEmit c p) := by
  have hi := Primrec.fst.comp Primrec.unpair
  have ht := Primrec.snd.comp Primrec.unpair
  have hr := decodeBoxIndex_prim.comp hi
  have hv : PrimrecPred (fun j : Nat=>validBoxTest (decodeBoxIndex j.unpair.1)=true) :=
    (validBox_prim.comp hr).of_eq (fun _=>by simp [validBoxTest,validBox])
  have he := Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair hi)
  have he' : PrimrecPred (fun j : Nat=>(Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact Primrec.ite (hv.and he') (Primrec.option_some.comp ((KBoxFormula_code_prim p).comp hr))
    (Primrec.const none)

theorem KBoxAxiomEmit_exact (c : Nat.Partrec.Code) (p : Nat) (A : Set ResourcePoint)
    (hc : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r))
    (z : FullFormula) :
    (∃ j,KBoxAxiomEmit c p j=some (godelFull z)) ↔
      ∃ r,validBox r ∧ boxAvoid A r ∧ z=KBoxFormula p r := by
  constructor
  · rintro ⟨j,hj⟩
    unfold KBoxAxiomEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let r := decodeBoxIndex j.unpair.1
      have hv : validBox r := by simpa [r,validBoxTest,validBox] using hh.1
      have ha := (hc r hv).mp ⟨j.unpair.2,by simp only [r,encode_decode_box]; exact hh.2⟩
      exact ⟨r,hv,ha,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨r,hv,ha,rfl⟩
    obtain ⟨k,hk⟩ := (hc r hv).mpr ha
    have ht : validBoxTest r=true := by simpa [validBoxTest,validBox] using hv
    exact ⟨Nat.pair (encodeBoxIndex r) k,by simp [KBoxAxiomEmit,Nat.unpair_pair,decode_encode_box,ht,hk]⟩

def KBoxBaseEmit (c₀ c : Nat.Partrec.Code) (p : Nat) (j : Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c₀ j.unpair.2 else KBoxAxiomEmit c p j.unpair.2

theorem KBoxBaseEmit_prim (c₀ c : Nat.Partrec.Code) (p : Nat) : Primrec (KBoxBaseEmit c₀ c p) := by
  have ht := Primrec.fst.comp Primrec.unpair
  have hi := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((baseAxiomEmit_prim c₀).comp hi)
    ((KBoxAxiomEmit_prim c p).comp hi)

/-- An explicit effective axiom list over the genuine literal closed
    V0 base, using only paired prime-probe boxes (or a single probe when
    one threshold is one). This direction requires no completeness. -/
theorem KCommonBoxSeed_godelEnumerable (p : Nat) (A : Set ResourcePoint)
    (h : CEBoxAvoid A) : GodelEnumerable (KCommonBoxSeed p A) := by
  obtain ⟨c₀,hc₀⟩:=closedV0_godelEnumerable
  obtain ⟨f,hf,hf'⟩:=h
  obtain ⟨c,hc⟩:=box_machine_code f hf
  have hc' : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r) :=
    fun r hr=>(hc r).trans (hf' r hr)
  have hpart : Partrec (fun j=>(KBoxBaseEmit c₀ c p j : Part Nat)) :=
    Computable.ofOption (KBoxBaseEmit_prim c₀ c p).to_comp
  obtain ⟨C,hC⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨C,?_⟩
  intro z
  simp only [hC,Part.mem_coe,Option.mem_def]
  constructor
  · rintro (hb|hr)
    · obtain ⟨j,hj⟩:=(baseAxiomEmit_exact c₀ z).mpr ((hc₀ z).mp hb)
      exact ⟨Nat.pair 0 j,by simp [KBoxBaseEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩:=(KBoxAxiomEmit_exact c p A hc' z).mpr hr
      exact ⟨Nat.pair 1 j,by simp [KBoxBaseEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold KBoxBaseEmit at hj
    split at hj
    · exact Or.inl ((hc₀ z).mpr ((baseAxiomEmit_exact c₀ z).mp ⟨_,hj⟩))
    · exact Or.inr ((KBoxAxiomEmit_exact c p A hc' z).mp ⟨_,hj⟩)


theorem KCommon_enum_recovers_boxes (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hP:∀ u∈A,KProper u)
    (h:GodelEnumerable (KCompactCommon p A)) : CEBoxAvoid A := by
  obtain ⟨c,hc⟩:=h
  refine ⟨fun r=>Nat.rfindOpt (KBoxSearch c p r),
    Partrec.rfindOpt (KBoxSearch_prim c p).to_comp,?_⟩
  intro r hr
  rw [KBoxSearch_dom,←hc,KCompact_box p q hpq A hP r hr]

theorem KCompact_enumerable_iff_boxes (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty) (hP:∀ u∈A,KProper u) :
    GodelEnumerable (KCompactCommon p A) ↔ CEBoxAvoid A := by
  constructor
  · exact KCommon_enum_recovers_boxes p q hpq A hP
  · intro h
    rw [←KCompact_common_box_presentation p q hpq A hA hn hP]
    exact actual_syntactic_enum _ (KCommonBoxSeed_godelEnumerable p A h)

theorem KCompact_self_axiomatizes (p:Nat) (A:Set ResourcePoint) (hn:A.Nonempty) :
    syntacticClosed (KCompactCommon p A)=KCompactCommon p A := by
  funext z
  apply propext
  constructor
  · rintro ⟨hs,h⟩ u hu
    exact ⟨hs,derives_replace (fun _ hw=>(hw u hu).2) h⟩
  · intro h
    obtain ⟨u,hu⟩:=hn
    exact ⟨(h u hu).1,.axiomOf h⟩

theorem KCompact_axiomatizable_iff_boxes (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty) (hP:∀ u∈A,KProper u) :
    (∃ T:Theory,GodelEnumerable T ∧ syntacticClosed T=KCompactCommon p A) ↔ CEBoxAvoid A := by
  rw [←KCompact_enumerable_iff_boxes p q hpq A hA hn hP]
  constructor
  · rintro ⟨T,hT,hEq⟩
    exact hEq ▸ actual_syntactic_enum T hT
  · intro h
    exact ⟨KCompactCommon p A,h,KCompact_self_axiomatizes p A hn⟩

theorem Kcantor_enumerable_iff_CEAbsent (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : GodelEnumerable (KcantorTheory p S) ↔ CEAbsent S := by
  unfold KcantorTheory
  exact (KCompact_enumerable_iff_boxes p q hpq _ (cantorFiber_compact S)
    ⟨_,cantorFiber_endpoint_lo S⟩ (Kcantor_proper S)).trans
    ⟨cantorFiber_boxes_imply_CEAbsent S,CEAbsent_implies_cantorFiber_boxes S⟩

theorem Kcantor_axiomatizable_iff_CEAbsent (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : (∃ T:Theory,GodelEnumerable T ∧ syntacticClosed T=KcantorTheory p S) ↔ CEAbsent S := by
  unfold KcantorTheory
  exact (KCompact_axiomatizable_iff_boxes p q hpq _ (cantorFiber_compact S)
    ⟨_,cantorFiber_endpoint_lo S⟩ (Kcantor_proper S)).trans
    ⟨cantorFiber_boxes_imply_CEAbsent S,CEAbsent_implies_cantorFiber_boxes S⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KClosedB_code_prim
#print axioms ATGPaperIIIActualMixedCut.KBoxFormula_code_prim
#print axioms ATGPaperIIIActualMixedCut.KBoxSearch_prim
#print axioms ATGPaperIIIActualMixedCut.KBoxSearch_dom
#print axioms ATGPaperIIIActualMixedCut.KBoxAxiomEmit_prim
#print axioms ATGPaperIIIActualMixedCut.KBoxAxiomEmit_exact
#print axioms ATGPaperIIIActualMixedCut.KBoxBaseEmit_prim
#print axioms ATGPaperIIIActualMixedCut.KCommonBoxSeed_godelEnumerable
#print axioms ATGPaperIIIActualMixedCut.KCommon_enum_recovers_boxes
#print axioms ATGPaperIIIActualMixedCut.KCompact_enumerable_iff_boxes
#print axioms ATGPaperIIIActualMixedCut.KCompact_self_axiomatizes
#print axioms ATGPaperIIIActualMixedCut.KCompact_axiomatizable_iff_boxes
#print axioms ATGPaperIIIActualMixedCut.Kcantor_enumerable_iff_CEAbsent
#print axioms ATGPaperIIIActualMixedCut.Kcantor_axiomatizable_iff_CEAbsent
