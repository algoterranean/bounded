import PaperIISourceNativeArithmetic
import PaperIISourceNativeBounded
import PaperIISourceNativeTrim
import PaperIISourceUniformMatrix
set_option maxHeartbeats 400000
namespace ATG.PaperII.SourceNativeBoundedOps
open PaperI.Native PCMKernelClosure PCMRecordFields
open SourceNativeEnv SourceNativeArithmetic SourceNativeBounded SourceNativeTrim SourceUniformMatrix
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVAxiomSchemas ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
open Classical
theorem fse_uniform : UniformOp (realizeCode Code.fSE):=by
  refine ⟨fun w=>fseWord (pairRaw (nth 0 w) (nth 1 w)),PCMWordCompFull.wordComp fseWord _ fseWord_rep
    (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1)),fun a=>?_⟩
  have h0:=projection a (0:Fin 2)
  have h1:=projection a (1:Fin 2)
  change nth 0 (encodeEnv a)=_ at h0
  change nth 1 (encodeEnv a)=_ at h1
  change fseWord (pairRaw (nth 0 (encodeEnv a)) (nth 1 (encodeEnv a)))=_
  rw [h0,h1]
  exact fseWord_exact (a 0).val (a 1).val

theorem bit_uniform:UniformOp bitOp:=by
  let f:=fun w=>bitAt (pairRaw (nth 0 w) (nth 1 w))
  have hF:BRep f:=PCMBooleanComp.boolComp bitAt _ bitAt_rep (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1))
  refine ⟨fun w=>if f w then [true] else [],PCMConditionalWord.gate_rep f _ hF (ProducerBasic.const_rep [true]),fun a=>?_⟩
  have h0:=projection a (0:Fin 2)
  have h1:=projection a (1:Fin 2)
  change nth 0 (encodeEnv a)=_ at h0
  change nth 1 (encodeEnv a)=_ at h1
  unfold bitOp
  rw [characteristic_encode]
  have he:f (encodeEnv a)=(a 1).val[(show Nat from a 0)]?.getD false:=by
    unfold f
    rw [h0,h1]
    exact bitAt_exact (a 0) (a 1).val
  change (if f (encodeEnv a) then [true] else [])=_
  rw [he]
  simp only [rawBit]
  split <;> simp_all

theorem minimum_uniform {k:Nat}{arg:Fin k→Ty}(p:Matrix (prepend arg))(t:Base arg)
    (hp:UniformMatrix p):UniformOp (boundedMin (predicate p) t.op):=by
  obtain ⟨f,hf,ef⟩:=hp
  obtain ⟨cap,hcap,ec⟩:=base_uniform t
  let test:=fun w=>f (extendRaw w)
  have ht:BRep test:=PCMBooleanComp.boolComp f extendRaw hf extendRaw_rep
  refine ⟨boundedLeast test cap id,boundedLeast_rep _ _ _ ht hcap PCMIdentity.identity_rep,fun a=>?_⟩
  rw [boundedLeast_exact,ec a]
  simp only [encodeCar,List.length_replicate,id_eq,boundedMin]
  congr 2
  funext i
  apply propext
  unfold test predicate
  rw [extend_raw_exact]
  exact ef _

theorem comprehension_uniform {k:Nat}{arg:Fin k→Ty}(p:Matrix (prepend arg))(t:Base arg)
    (hp:UniformMatrix p):UniformOp (comp (predicate p) t.op):=by
  obtain ⟨f,hf,ef⟩:=hp
  obtain ⟨cap,hcap,ec⟩:=base_uniform t
  let test:=fun w=>f (extendRaw w)
  have ht:BRep test:=PCMBooleanComp.boolComp f extendRaw hf extendRaw_rep
  refine ⟨fun w=>trimNative (boundedMask test cap id w),PCMWordCompFull.wordComp trimNative _
    trimNative_rep (boundedMask_rep _ _ _ ht hcap PCMIdentity.identity_rep),fun a=>?_⟩
  change trimNative (boundedMask test cap id (encodeEnv a))=_
  rw [trimNative_exact,boundedMask_exact,ec a]
  simp only [encodeCar,List.length_replicate,id_eq,comp,bits]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    unfold test predicate
    rw [extend_raw_exact]
    have he:=ef (extend i a)
    apply Bool.eq_iff_iff.mpr
    simpa using he

#print axioms fse_uniform
#print axioms bit_uniform
#print axioms minimum_uniform
#print axioms comprehension_uniform
end
end ATG.PaperII.SourceNativeBoundedOps
