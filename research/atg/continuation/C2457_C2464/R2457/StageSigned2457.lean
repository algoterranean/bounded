import RepresentedPack2457
import MarkedSafety2457
import GuardedLinked2463

namespace ATG.PaperII.FixedPack2457
open ATG.AdviceNative2431 (Seq FlatRecipe represented SR satCoords flat_enumeration)
open ATG.PaperII.BatchPhysical2451 (FixedStageTruth LegalQuery rawOf rawOf_mark guardStage guardedRuntime schedule)
open ATG.PaperII.BatchRuntime2443 (concretePack nativeChecker)
open ATG.PaperII.BatchNativeConflict2449 (pickedRow guarded_stage_sound)
open ATG.PaperII.MarkedSafety2457 (marked_actual_safe)
open BatchModel (Raw Pack Row GlobalSafety Unbounded val residual negativeRaws liftPack)
open PCMEnum (Routine)
open ATG.C2438 (markNum)
open ATG.PaperII.WRepWord2458 (markNum_bits_exact)
open ATG.BinaryPVCut (decode_bits)
open Filter PaperI.Native
noncomputable section
set_option maxHeartbeats 1600000

/-- Only the two genuine residual-output and lift-output producers remain
after the actual selected row, receipt, and full raw safety checks. -/
def ResidualLiftFields (r:Routine)(U:Ultrafilter Nat):Prop:=
  ∀ F:SR U,∀ i j,
    (∀ᶠ m in (U:Filter Nat),LegalQuery F.val m) →
    (∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row) →
    represented U (fun m=>markNum (residual (negativeRaws (concretePack j m)))) ∧
    ∀ W:SR U,
      (∀ᶠ m in (U:Filter Nat),val (F.val m).bits (W.val m).bits=true) →
      (∀ᶠ m in (U:Filter Nat),(pickedRow r (fun m=>rawOf (F.val m)) i j m).bit=false) →
      represented U (fun m=>markNum (liftPack (concretePack j m)
      (pickedRow r (fun m=>rawOf (F.val m)) i j m).raw (W.val m).bits))

theorem legal_mark (U:Ultrafilter Nat)(F:SR U)
    (h:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m):
    ∀ᶠ m in (U:Filter Nat),(F.val m).bits=mark (rawOf (F.val m)):=by
  apply h.mono
  intro m hm
  have hn:F.val m≠0:=by
    intro he
    have hh:LegalQuery F.val m:=hm
    unfold LegalQuery at hh
    rw [he] at hh
    obtain ⟨cnf,hcnf⟩:=Option.isSome_iff_exists.mp hh
    have henc:=RawParser.parse_sound hcnf
    simp [ATG.PaperII.encodeCNF] at henc
  exact (rawOf_mark _ hn).symm

theorem stage_truth_positive (r:Routine)(U:Ultrafilter Nat)(F:SR U)(i j:Nat)
    (hlegal:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m)
    (hs:∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row ∧ row.bit=true):
    satCoords F:=by
  obtain ⟨W,hW,hv⟩:=fixed_stage_positive r U F.val F.property (fun m=>rawOf (F.val m)) i j
    ((legal_mark U F hlegal).and hs)
  exact ⟨⟨W,hW⟩,hv⟩

theorem signed_truth_of_residual_lifts (r:Routine)(U:Ultrafilter Nat)
    (uu:Unbounded (PCMFiniteModel.asLarge U))
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (fields:ResidualLiftFields r U):FixedStageTruth r U:=by
  intro F i j v hlegal hs
  have hmark:=legal_mark U F hlegal
  have hstage : ∀ᶠ m in (U:Filter Nat),∃ row,guardStage r m (rawOf (F.val m)) (i,j)=some row := hs.mono (fun m ⟨row,_,ht,_⟩=>⟨row,ht⟩)
  have rC:represented U (fun m=>markNum (concretePack j m).receipt):=
    (fixed_stage_represented_fields r U F.val F.property (fun m=>rawOf (F.val m)) i j (hmark.and hstage)).2.2
  constructor
  · intro hv
    exact stage_truth_positive r U F i j hlegal
      (hs.mono (fun m ⟨row,_,ht,hb⟩=>⟨row,ht,hb.trans hv⟩))
  · intro hSat
    by_contra hn
    have hv:v=false:=by cases v <;> simp_all
    obtain ⟨W,hW⟩:=hSat
    obtain ⟨rF,rW⟩:=fields F i j hlegal hstage
    let R:=fun m=>residual (negativeRaws (concretePack j m))
    let C:=fun m=>(concretePack j m).receipt
    let A:=fun m=>liftPack (concretePack j m)
      (pickedRow r (fun m=>rawOf (F.val m)) i j m).raw (W.val m).bits
    have hneg:∀ᶠ m in (U:Filter Nat),(pickedRow r (fun m=>rawOf (F.val m)) i j m).bit=false:=
      hs.mono (fun m ⟨row,_,ht,hb⟩=>by simpa [pickedRow,ht] using hb.trans hv)
    have rA:represented U (fun m=>markNum (A m)):=rW W hW hneg
    have hall:=hs.and (hmark.and hW)
    have hc:∀ᶠ m in (U:Filter Nat),nativeChecker r m (R m) (C m)=true:=by
      apply hall.mono
      intro m ⟨⟨row,_,ht,hb⟩,he,hval⟩
      have hp:=guarded_stage_sound r m (rawOf (F.val m)) (i,j) row ht
      have hw:val row.raw (W.val m).bits=true:=by rw [hp.2.2,←he];exact hval
      exact (BatchModel.negative_conflict _ _ _ _ hp.1 _ hp.2.1 (hb.trans hv) hw).1
    have ha:∀ᶠ m in (U:Filter Nat),val (R m) (A m)=true:=by
      apply hall.mono
      intro m ⟨⟨row,_,ht,hb⟩,he,hval⟩
      have hp:=guarded_stage_sound r m (rawOf (F.val m)) (i,j) row ht
      have hw:val row.raw (W.val m).bits=true:=by rw [hp.2.2,←he];exact hval
      simpa [R,A,pickedRow,ht] using (BatchModel.negative_conflict _ _ _ _ hp.1 _ hp.2.1 (hb.trans hv) hw).2
    obtain ⟨g,hg⟩:=flat_enumeration
    have hRr:=RecipeRoster2450.represented_to_rawRep g hg U _ rF
    have hCr:=RecipeRoster2450.represented_to_rawRep g hg U _ rC
    have hAr:=RecipeRoster2450.represented_to_rawRep g hg U _ rA
    simp only [markNum_bits_exact] at hRr hCr hAr
    exact marked_actual_safe r g safe U uu R C A hRr hCr hAr hc ha

#print axioms stage_truth_positive
#print axioms signed_truth_of_residual_lifts
end
end ATG.PaperII.FixedPack2457
