import PaperIIPCMClockEndpoints
import PaperIIPCMClockIndexed
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMClockExactEndpoints
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot ConePack
open PCMRecordHeadStep PCMRecordLengthOrder PCMUnaryProduct PCMClockLocalRecurrence
/-- Use the same four-field layout as the recurrence check, but test only
the initial and final rows of the actual capped clock. -/
def belowEndpointCheck (w:Word):Bool:=
  arity 4 w && positiveUnary (baseWord w) && positiveUnary (capWord w) &&
  expectedHot oldRow w && expectedHot newRow w &&
  eqW oldVal (fun _=>[true]) w && eqW newVal (fun w=>predWord (capWord w)) w

theorem belowEndpointCheck_rep : BRep belowEndpointCheck := by
  have hbase:=PCMBooleanComp.boolComp _ _ positiveUnary_rep (nth_rep 0)
  have hcap:=PCMBooleanComp.boolComp _ _ positiveUnary_rep (nth_rep 1)
  have hhot1:=expectedHot_rep _ (nth_rep 2)
  have hhot2:=expectedHot_rep _ (nth_rep 3)
  have hstart:=eqW_rep _ _ oldVal_rep (ProducerBasic.const_rep [true])
  have hend:=eqW_rep _ _ newVal_rep (PCMWordCompFull.wordComp predWord capWord predWord_rep (nth_rep 1))
  exact PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
       (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (arity_rep 4) hbase) hcap)
       hhot1) hhot2) hstart) hend

theorem belowEndpointCheck_exact (b τ:Nat) (old new:Word) (hb:0<b) (hτ:0<τ) :
    belowEndpointCheck (encode [List.replicate b true,List.replicate τ true,old,new])=true ↔
      decodeHot (τ+1) old=some 1 ∧ decodeHot (τ+1) new=some (τ-1) := by
  let w:=encode [List.replicate b true,List.replicate τ true,old,new]
  have hA:arity 4 w=true:=(arity_decode _ _).mpr ⟨_,rfl,ConePack.decode_complete _⟩
  have hB:baseWord w=List.replicate b true:=nth_encode _ _ (by simp)
  have hT:capWord w=List.replicate τ true:=nth_encode _ _ (by simp)
  have hO:oldRow w=old:=nth_encode _ _ (by simp)
  have hN:newRow w=new:=nth_encode _ _ (by simp)
  have hposB:positiveUnary (baseWord w)=true:=by simp [positiveUnary,hB,PCMCertFront1057.unaryOK,hb.ne']
  have hposT:positiveUnary (List.replicate τ true)=true:=by simp [positiveUnary,PCMCertFront1057.unaryOK,hτ.ne']
  change belowEndpointCheck w=true ↔ _
  unfold belowEndpointCheck
  simp only [Bool.and_eq_true,hA,hposB,hT,hposT,true_and,expectedHot_exact,hO,hN,List.length_replicate]
  rw [eqW_exact,eqW_exact]
  simp only [oldVal,newVal,hO,hN,hT,predWord_unary]
  constructor
  · rintro ⟨⟨⟨ho,hn⟩,hs⟩,he⟩
    obtain ⟨u,hu⟩:=Option.isSome_iff_exists.mp ho
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp hn
    have hU:=hotVal_exact hu
    have hV:=hotVal_exact hv
    have h1:u=1:=by simpa [hU] using congrArg List.length hs
    have h2:v=τ-1:=by simpa [hV] using congrArg List.length he
    exact ⟨by simpa [h1] using hu,by simpa [h2] using hv⟩
  · rintro ⟨hu,hv⟩
    simp [hu,hv,hotVal_exact hu,hotVal_exact hv]

/-- Mathematical reduction of complete clock validation to the genuinely
native endpoint and adjacent-pair predicates. This does not yet assert
that arbitrary record traversal itself has a native implementation. -/
theorem exact_rect_local (b τ d:Nat) (rows:List Word)
    (hb:0<b) (hτ:0<τ) (hd:0<d) (hlen:rows.length=d+1) :
    (rows=ClockRecord.rectangle b τ d ∧ cappedValue b τ d=τ-1) ↔
      belowEndpointCheck (clockPair b τ (rows.getD 0 []) (rows.getD d []))=true ∧
      ∀ i<d, localCheck (clockPair b τ (rows.getD i []) (rows.getD (i+1) []))=true := by
  have decodeRect (j:Nat) (hj:j≤d) :
      decodeHot (τ+1) ((ClockRecord.rectangle b τ d).getD j []) = some (cappedValue b τ j) := by
    have hlt:j<d+1:=by omega
    have hv:cappedValue b τ j<τ+1:=by have :=ClockRecord.cappedValue_le b τ j hτ; omega
    apply decodeHot_exact.mpr
    refine ⟨hv,?_⟩
    simp [ClockRecord.rectangle,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hlt,ClockRecord.oneHot,PaperI.Native.oneHot]
    intro a ha; by_cases h : a = cappedValue b τ j <;> simp [h]
  constructor
  · intro h
    obtain ⟨hr,hpow⟩:=h
    rw [hr]
    have hlast: cappedValue b τ d=τ-1:=hpow
    constructor
    · apply (belowEndpointCheck_exact b τ _ _ hb hτ).mpr
      exact ⟨by simpa [cappedValue] using decodeRect 0 (by omega),by simpa [hlast] using decodeRect d (by omega)⟩
    · intro i hi
      apply (localCheck_exact b τ _ _ hb hτ).mpr
      exact ⟨_,_,decodeRect i (by omega),decodeRect (i+1) (by omega),rfl⟩
  · rintro ⟨he,hp⟩
    have ends:=(belowEndpointCheck_exact b τ _ _ hb hτ).mp he
    have decodeRow (j:Nat) (hj:j≤d) :
        decodeHot (τ+1) (rows.getD j [])=some (cappedValue b τ j) := by
      induction j with
      | zero => exact ends.1
      | succ j ih =>
        obtain ⟨u,v,hu,hv,hm⟩:=(localCheck_exact b τ _ _ hb hτ).mp (hp j (by omega))
        have eu: u=cappedValue b τ j:=Option.some.inj (hu.symm.trans (ih (by omega)))
        rw [eu] at hm
        simpa [hm,cappedValue] using hv
    have hlast:cappedValue b τ d=τ-1:=Option.some.inj ((decodeRow d (by omega)).symm.trans ends.2)
    have hr:rows=ClockRecord.rectangle b τ d:=by
      apply List.ext_getElem
      · simpa [ClockRecord.rectangle] using hlen
      · intro j hj hj'
        have heq:rows.getD j []=PaperI.Native.oneHot (τ+1) (cappedValue b τ j):=(decodeHot_exact.mp (decodeRow j (by omega))).2
        have heq':(ClockRecord.rectangle b τ d).getD j []=PaperI.Native.oneHot (τ+1) (cappedValue b τ j):=(decodeHot_exact.mp (decodeRect j (by omega))).2
        simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] using heq.trans heq'.symm
    exact ⟨hr,hlast⟩
#print axioms belowEndpointCheck
#print axioms belowEndpointCheck_rep
#print axioms belowEndpointCheck_exact
#print axioms exact_rect_local
open PCMClockIndexed
/-- Dynamic exact full-clock endpoint: the capped recurrence has
cap time+1 and ends at time, NOT at the cap. This distinction matters
for timeout-verification equality rather than first-accept upper bound. -/
def exactEndpoints (w:Word):Bool:=belowEndpointCheck (makeInput (fun _=>[]) queryRow w)

theorem exactEndpoints_rep : BRep exactEndpoints :=
  PCMBooleanComp.boolComp belowEndpointCheck _ belowEndpointCheck_rep
    (makeInput_rep _ _ (ProducerBasic.const_rep []) queryRow_rep)

theorem exact_indexed (b t d:Nat) (ls:List Word)
    (hb:0<b) (hd:0<d) (hlen:ls.length=d+1) :
    (ls=ClockRecord.rectangle b (t+1) d ∧ cappedValue b (t+1) d=t) ↔
      exactEndpoints (supplied b (t+1) ls d)=true ∧
      ∀ i<d, adjacent (supplied b (t+1) ls i)=true := by
  have h := exact_rect_local b (t+1) d ls hb (by omega) hd hlen
  simpa [exactEndpoints,adjacent,endpoint_input,adjacent_input] using h

#print axioms exactEndpoints_rep
#print axioms exact_indexed
end ATG.PaperII.PCMClockExactEndpoints
