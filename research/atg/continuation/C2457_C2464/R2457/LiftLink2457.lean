import RepresentedNegative2457
import NegativeIndex2457
namespace ATG.PaperII.FixedPack2457
open ATG.AdviceNative2431 (represented SR)
open ATG.PaperII.WRepRepresented2458 (wrep_raw_tuple_rep wrep_unary_marked_rep)
open ATG.C2438 (markNum)
open BatchPhysical2451 (guardStage LegalQuery rawOf)
open BatchRuntime2443 (concretePack)
open BatchNativeConflict2449 (pickedRow guarded_stage_sound)
open BatchModel (Raw negativeRaws liftPack liftResidual val rawIndex)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep)
open PCMRecordCompose (packFields packFields_rep)
open PCMEnum (Routine)
open Filter
noncomputable section
set_option maxHeartbeats 1600000

def LiftCompiler (f:Raw→Raw):Prop:=
  ∀ (L:List Raw)(i:Nat)(F A:Raw),
    (∀ w∈L,(RawParser.parse w).isSome=true) →
    L[i]?=some F → val F A=true →
    f (ConePack.encode [ConePack.encode L,List.replicate i true,A])=liftResidual L i A

def indexAdapter (w:Raw):Raw:=negativeIndex (pairRaw (nth 0 w) (nth 1 w))
theorem indexAdapter_rep:WRep indexAdapter:=
  PCMWordCompFull.wordComp negativeIndex (fun w=>pairRaw (nth 0 w) (nth 1 w)) negativeIndex_rep
    (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1))

theorem indexAdapter_exact (L:List Raw)(F:Raw):
    indexAdapter (ConePack.encode [ConePack.encode L,F])=List.replicate (rawIndex L F) true:=by
  rw [indexAdapter,PCMRecordFields.nth_encode,PCMRecordFields.nth_encode]
  · exact negativeIndex_exact L F
  · simp
  · simp

theorem fixed_stage_negative_index (r:Routine)(U:Ultrafilter Nat)(F:SR U)(i j:Nat)
    (hlegal:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m)
    (hs:∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row):
    represented U (fun m=>markNum (List.replicate (rawIndex (negativeRaws (concretePack j m)) (F.val m).bits) true)):=by
  have hL:=fixed_stage_negative_roster r U F i j hlegal hs
  have hF:=wrep_unary_marked_rep U id PCMIdentity.identity_rep F.val F.property
  let R:Fin 2→Nat→Raw:=![fun m=>ConePack.encode (negativeRaws (concretePack j m)),fun m=>(F.val m).bits]
  have hR:∀ k,represented U (fun m=>markNum (R k m)):=by
    intro k; fin_cases k
    · exact hL
    · exact hF
  have h:=wrep_raw_tuple_rep U indexAdapter indexAdapter_rep R hR
  apply ATG.AdviceNative2431.represented_equiv U h
  exact Filter.Eventually.of_forall (fun m=>by
    change markNum (List.replicate (rawIndex (negativeRaws (concretePack j m)) (F.val m).bits) true)=
      markNum (indexAdapter (ConePack.encode [ConePack.encode (negativeRaws (concretePack j m)),(F.val m).bits]))
    rw [indexAdapter_exact])

theorem actual_lift_fields (r:Routine)(U:Ultrafilter Nat)(f:Raw→Raw)(hf:WRep f)
    (hex:LiftCompiler f):LiftFields r U:=by
  intro F i j hl hs W hv hn
  let L:=fun m=>negativeRaws (concretePack j m)
  let ord:=fun m=>List.replicate (rawIndex (L m) (F.val m).bits) true
  have hL:=fixed_stage_negative_roster r U F i j hl hs
  have hord:=fixed_stage_negative_index r U F i j hl hs
  have hW:=wrep_unary_marked_rep U id PCMIdentity.identity_rep W.val W.property
  let R:Fin 3→Nat→Raw:=![fun m=>ConePack.encode (L m),ord,fun m=>(W.val m).bits]
  have hR:∀ k,represented U (fun m=>markNum (R k m)):=by
    intro k;fin_cases k
    · exact hL
    · exact hord
    · exact hW
  have h:=wrep_raw_tuple_rep U f hf R hR
  apply ATG.AdviceNative2431.represented_equiv U h
  have hmark:=legal_mark U F hl
  apply (hs.and (hn.and (hv.and hmark))).mono
  intro m ⟨⟨row,ht⟩,hno,hval,hm⟩
  have hp:=guarded_stage_sound r m (rawOf (F.val m)) (i,j) row ht
  have hneg:row.bit=false:=by simpa [pickedRow,ht] using hno
  have hmem:row.raw∈L m:=BatchModel.neg_mem _ _ hp.2.1 hneg
  have hF:row.raw=(F.val m).bits:=hp.2.2.trans hm.symm
  have hlegal:∀ w∈L m,(RawParser.parse w).isSome=true:=by
    intro w hw
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hw
    exact hp.1.2.1 a (List.mem_filter.mp ha).1
  have hindex:(L m)[rawIndex (L m) (F.val m).bits]?=some (F.val m).bits:=
    BatchModel.rawIndex_correct _ _ (hF ▸ hmem)
  change markNum (liftPack (concretePack j m)
      (pickedRow r (fun m=>rawOf (F.val m)) i j m).raw (W.val m).bits)=
    markNum (f (ConePack.encode [ConePack.encode (L m),ord m,(W.val m).bits]))
  rw [pickedRow,ht]
  change markNum (liftPack (concretePack j m) row.raw (W.val m).bits)=_
  rw [hF]
  unfold ord
  rw [hex _ _ _ _ hlegal hindex hval]
  rfl

#print axioms fixed_stage_negative_index
#print axioms actual_lift_fields
end
end ATG.PaperII.FixedPack2457
