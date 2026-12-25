import PaperIIPCMUnaryProduct
import PaperIIPCMRecordLengthOrder
import PaperIIPCMRecordHeadStep
import PaperIIPCMCertFront1057

/-! Actual native local capped arithmetic check at one supplied clock
row pair. The base and time cap are supplied as unary words;
the old/new row are supplied literally, and selected values are decoded
from their exact one-hot representation. No variable-exponent clock
is evaluated, and the intermediate unary product is at most a product
of two written field lengths. -/
set_option maxHeartbeats 4000000
namespace ATG.PaperII.PCMClockLocalRecurrence
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot ConePack
open PCMRecordHeadStep PCMRecordLengthOrder PCMUnaryProduct

def baseWord:Word→Word:=nth 0
def capWord:Word→Word:=nth 1
def oldRow:Word→Word:=nth 2
def newRow:Word→Word:=nth 3
def clockWidth (w:Word):Word:=capWord w++[true]
def oldVal (w:Word):Word:=List.replicate ((oldRow w).findIdx id) true
def newVal (w:Word):Word:=List.replicate ((newRow w).findIdx id) true
def productInput (w:Word):Word:=
  List.replicate (baseWord w).length true++[false]++oldVal w
def productWord (w:Word):Word:=unaryProduct (productInput w)

theorem clockWidth_rep : WRep clockWidth :=
  ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep [true])
theorem oldVal_rep : WRep oldVal :=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (nth 2) hotIndex_rep (nth_rep 2)
theorem newVal_rep : WRep newVal :=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (nth 3) hotIndex_rep (nth_rep 3)
theorem productInput_rep : WRep productInput := by
  have h:=PCMWordCompFull.wordComp _ _ ProducerBasic.unary_rep (nth_rep 0)
  exact ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _ h (ProducerBasic.const_rep [false])) oldVal_rep
theorem productWord_rep : WRep productWord :=
  PCMWordCompFull.wordComp unaryProduct productInput unaryProduct_rep productInput_rep

theorem productWord_exact (w:Word) :
    productWord w=List.replicate ((baseWord w).length*(oldVal w).length) true := by
  unfold productWord productInput unaryProduct
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]

def expectedHot (f:Word→Word) (w:Word):Bool:=hotField (pairRaw (clockWidth w) (f w))
theorem expectedHot_rep (f:Word→Word) (hf:WRep f) : BRep (expectedHot f) :=
  PCMBooleanComp.boolComp hotField (fun w=>pairRaw (clockWidth w) (f w)) hotField_rep (PCMPairFull.pair _ _ clockWidth_rep hf)

def positiveUnary (w:Word):Bool:=PCMCertFront1057.unaryOK w && !(w==[])
theorem positiveUnary_rep : BRep positiveUnary :=
  PCMConjunctionFull.conjunction _ _ PCMCertFront1057.unaryOK_rep
    (PCMBooleanClosure.complement _ (eqConst_rep []))

/-- The capped recursor is checked by two actual native comparisons and
exact unary equality. These cases overlap harmlessly at the cap. -/
def localCheck (w:Word):Bool:=
  arity 4 w && positiveUnary (baseWord w) && positiveUnary (capWord w) &&
    expectedHot oldRow w && expectedHot newRow w &&
    ((lenLE productWord capWord w && eqW newVal productWord w) ||
     (lenLE capWord productWord w && eqW newVal capWord w))

theorem localCheck_rep : BRep localCheck := by
  have hbase:=PCMBooleanComp.boolComp _ _ positiveUnary_rep (nth_rep 0)
  have hcap:=PCMBooleanComp.boolComp _ _ positiveUnary_rep (nth_rep 1)
  have hhot1:=expectedHot_rep _ (nth_rep 2)
  have hhot2:=expectedHot_rep _ (nth_rep 3)
  have hle1:=lenLE_rep _ _ productWord_rep (nth_rep 1)
  have hle2:=lenLE_rep _ _ (nth_rep 1) productWord_rep
  have heq1:=eqW_rep _ _ newVal_rep productWord_rep
  have heq2:=eqW_rep _ _ newVal_rep (nth_rep 1)
  have hc1:=PCMConjunctionFull.conjunction _ _ hle1 heq1
  have hc2:=PCMConjunctionFull.conjunction _ _ hle2 heq2
  have hc:=PCMBooleanClosure.disjunction _ _ hc1 hc2
  exact PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (arity_rep 4) hbase) hcap)
      hhot1) hhot2) hc

theorem hotVal_exact {n v:Nat} {row:Word} (h:decodeHot n row=some v) :
    row.findIdx id=v := by
  unfold decodeHot at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · simp at h

theorem expectedHot_exact (f:Word→Word) (w:Word) :
    expectedHot f w=true ↔ (decodeHot ((capWord w).length+1) (f w)).isSome=true := by
  unfold expectedHot
  rw [hotField_exact]
  simp [clockWidth]

/-- Exact mathematical local recurrence contract, with actual native
record validation for all supplied fields. -/
theorem localCheck_exact (b τ:Nat) (old new:Word) (hb:0<b) (hτ:0<τ) :
    localCheck (encode [List.replicate b true,List.replicate τ true,old,new])=true ↔
      ∃ u v,decodeHot (τ+1) old=some u ∧
        decodeHot (τ+1) new=some v ∧ v=min τ (b*u) := by
  let w:=encode [List.replicate b true,List.replicate τ true,old,new]
  have hA:arity 4 w=true:=by exact (arity_decode _ _).mpr ⟨_,rfl,ConePack.decode_complete _⟩
  have hB:baseWord w=List.replicate b true:=nth_encode _ _ (by simp)
  have hT:capWord w=List.replicate τ true:=nth_encode _ _ (by simp)
  have hO:oldRow w=old:=nth_encode _ _ (by simp)
  have hN:newRow w=new:=nth_encode _ _ (by simp)
  have hposB:positiveUnary (baseWord w)=true:=by simp [positiveUnary,hB,PCMCertFront1057.unaryOK,hb.ne']
  have hposT:positiveUnary (List.replicate τ true)=true:=by simp [positiveUnary,PCMCertFront1057.unaryOK,hτ.ne']
  change localCheck w=true ↔ _
  unfold localCheck
  simp only [Bool.and_eq_true,Bool.or_eq_true,hA,hposB,hT,hposT,true_and,
    expectedHot_exact,hO,hN,List.length_replicate]
  constructor
  · rintro ⟨⟨ho,hn⟩,h⟩
    obtain ⟨u,hu⟩:=Option.isSome_iff_exists.mp ho
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp hn
    have hU:=hotVal_exact hu
    have hV:=hotVal_exact hv
    have hOld:oldVal w=List.replicate u true:=by simp [oldVal,hO,hU]
    have hNew:newVal w=List.replicate v true:=by simp [newVal,hN,hV]
    have hProd:productWord w=List.replicate (b*u) true:=by simp [productWord_exact,hB,hOld]
    refine ⟨u,v,hu,hv,?_⟩
    rcases h with ⟨hle,heq⟩|⟨hle,heq⟩
    · have hl:(b*u)≤τ:=by simpa [hProd,hT] using (lenLE_exact _ _ _).mp hle
      have he:v=b*u:=by
        have E:=congrArg List.length ((eqW_exact _ _ _).mp heq)
        simpa [hNew,hProd] using E
      rw [Nat.min_eq_right hl,he]
    · have hl:τ≤b*u:=by simpa [hProd,hT] using (lenLE_exact _ _ _).mp hle
      have he:v=τ:=by
        have E:=congrArg List.length ((eqW_exact _ _ _).mp heq)
        simpa [hNew,hT] using E
      rw [Nat.min_eq_left hl,he]
  · rintro ⟨u,v,hu,hv,hmin⟩
    have hU:=hotVal_exact hu
    have hV:=hotVal_exact hv
    have hOld:oldVal w=List.replicate u true:=by simp [oldVal,hO,hU]
    have hNew:newVal w=List.replicate v true:=by simp [newVal,hN,hV]
    have hProd:productWord w=List.replicate (b*u) true:=by simp [productWord_exact,hB,hOld]
    refine ⟨⟨by simp [hu],by simp [hv]⟩,?_⟩
    by_cases h:(b*u)≤τ
    · left
      refine ⟨(lenLE_exact _ _ _).mpr (by simpa [hProd,hT] using h),?_⟩
      apply (eqW_exact _ _ _).mpr
      simp [hNew,hProd,hmin,Nat.min_eq_right h]
    · right
      have h':τ≤b*u:=by omega
      refine ⟨(lenLE_exact _ _ _).mpr (by simpa [hProd,hT] using h'),?_⟩
      apply (eqW_exact _ _ _).mpr
      simp [hNew,hT,hmin,Nat.min_eq_left h']

#print axioms productWord_rep
#print axioms productWord_exact
#print axioms localCheck_rep
#print axioms hotVal_exact
#print axioms expectedHot_exact
#print axioms localCheck_exact
end ATG.PaperII.PCMClockLocalRecurrence
