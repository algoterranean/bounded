import PaperIISourceNativeArithmetic
import PaperIISourceNativeTrim
import PaperIISourceUniformMatrix
set_option maxHeartbeats 300000
namespace ATG.PaperII.SourceNativeRecStep
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordSlices PCMRecordLengthOrder
open SourceNativeEnv SourceNativeArithmetic SourceNativeTrim
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVLanguage
noncomputable section
def saturatingTake (w:Word):Word:=if lenLE left right w then takeBy left right w else right w
theorem saturatingTake_rep:WRep saturatingTake:=PCMConditionalWord.ifWord_rep (lenLE left right) (takeBy left right) right
  (lenLE_rep _ _ PCMLeft.left_rep PCMRight.right_rep) (takeBy_rep _ _ PCMLeft.left_rep PCMRight.right_rep) PCMRight.right_rep
theorem saturatingTake_exact (n:Nat)(w:Word):saturatingTake (pairRaw (List.replicate n true) w)=w.take n:=by
  let x:=pairRaw (List.replicate n true) w
  have hl:(left x).length=n:=by simp [x,left_pair]
  have hr:right x=w:=right_pair _ _
  change saturatingTake x=_
  unfold saturatingTake
  by_cases h:n≤w.length
  · have he:lenLE left right x=true:=(lenLE_exact _ _ _).mpr (by rw [hl,hr];exact h)
    rw [if_pos he,takeBy_exact _ _ _ (by rw [hl,hr];exact h),hl,hr]
  · have he:lenLE left right x=false:=Bool.eq_false_iff.mpr (fun e=>h (by have hh:=(lenLE_exact _ _ _).mp e; rwa [hl,hr] at hh))
    rw [he,hr]
    simp [List.take_of_length_le (by omega : w.length ≤ n)]
def truncateRaw (w:Word):Word:=trimNative (saturatingTake w)
theorem truncateRaw_rep:WRep truncateRaw:=PCMWordCompFull.wordComp trimNative saturatingTake trimNative_rep saturatingTake_rep
theorem truncateRaw_exact (n:Nat)(w:Word):truncateRaw (pairRaw (List.replicate n true) w)=ATG.CanonicalStrings.trim (w.take n):=by
  rw [truncateRaw,saturatingTake_exact,trimNative_exact]
theorem prepend_exact {k:Nat}{arg:Fin k→Ty}(s:Ty)(a:Env arg)(z:Car s):
    extendRaw (pairRaw (encodeCar s z) (encodeEnv a))=encodeEnv (extendSort s z a):=by
  simp only [extendRaw,left_pair,right_pair,mark_pairRaw,encodeEnv,List.ofFn_succ,extendSort]
  rfl
theorem boundedStep_uniform {k:Nat}{arg:Fin k→Ty}(h:Op (k+2) (StepCtx arg) .str)(t:Base (prepend arg))
    (hh:UniformOp h):∃ f:Word→Word,WRep f ∧ ∀ (y:Nat)(x:Env arg)(z:Car .str),
       f (pairRaw (encodeCar .str z) (encodeEnv (extend y x)))=
       encodeCar .str (truncate (callH h y x z) (t.op.run (extend y x))) :=by
  obtain ⟨step,hs,es⟩:=hh
  obtain ⟨cap,hc,ec⟩:=base_uniform t
  let g:=fun w=>step (extendRaw w)
  let b:=fun w=>cap (right w)
  refine ⟨fun w=>truncateRaw (pairRaw (b w) (g w)),PCMWordCompFull.wordComp truncateRaw _ truncateRaw_rep
    (PCMPairFull.pair _ _ (PCMWordCompFull.wordComp cap right hc PCMRight.right_rep)
      (PCMWordCompFull.wordComp step extendRaw hs extendRaw_rep)),fun y x z=>?_⟩
  have hz:=prepend_exact .str (extend y x) z
  have hv:=es (extendSort .str z (extend y x))
  change truncateRaw (pairRaw (cap (right (pairRaw (encodeCar .str z) (encodeEnv (extend y x)))))
    (step (extendRaw (pairRaw (encodeCar .str z) (encodeEnv (extend y x))))))=_
  rw [right_pair,ec,hz,hv]
  exact truncateRaw_exact _ _
#print axioms saturatingTake_exact
#print axioms truncateRaw_rep
#print axioms truncateRaw_exact
#print axioms prepend_exact
#print axioms boundedStep_uniform
end
end ATG.PaperII.SourceNativeRecStep
