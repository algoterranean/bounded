import PaperIISourceRoutineTotal
import PaperIIPCMNativeComplete
import PaperIISourceMarkerClosure

/-! Exact equivalence between native word compilation and the finite
first-terminal source routine class, including originally rejecting
source outputs. Closure on represented coordinates follows by
actual compilation and the U-large equalities. -/
namespace ATG.PaperII.SourceNativeClosure
open PaperI.Native PCMKernelClosure PCMNormalizeSearch
open SourceModel SourceMarkerClosure SaturatedSourceHull
abbrev Bits := PaperI.Native.Bits

theorem total_has_routine (f : Word→Word) (hf:TotalRaw f) :
    ∃ R : SourceModel.Routine,∀ x,SourceModel.value R x=f x := by
  obtain ⟨P,d,hd,hP⟩:=hf
  exact ⟨PCMTotalSerial.ofSpec P d f hP,PCMTotalSerial.ofSpec_value P d f hP⟩

theorem source_wrep (R : SourceModel.Routine) : WRep (SourceModel.value R) := by
  have ht:=SourceRoutineTotal.source_total (markRoutine R)
  have he:SourceModel.value (markRoutine R)=(fun x=>mark (SourceModel.value R x)):=funext (mark_value R)
  rw [he] at ht
  exact PCMTotalSerial.to_WRep _ ht

theorem wrep_has_routine (f : Word→Word) (hf:WRep f) :
    ∃ R : SourceModel.Routine,∀ x,SourceModel.value R x=f x :=
  total_has_routine f (PCMPairTransforms.field_total f hf)

theorem wrep_iff_source (f : Word→Word) :
    WRep f ↔ ∃ R : SourceModel.Routine,∀ x,SourceModel.value R x=f x := by
  constructor
  · exact wrep_has_routine f
  · rintro ⟨R,hR⟩
    rw [←funext hR]
    exact source_wrep R

theorem total_iff_source (f : Word→Word) :
    TotalRaw f ↔ ∃ R : SourceModel.Routine,∀ x,SourceModel.value R x=f x := by
  constructor
  · exact total_has_routine f
  · rintro ⟨R,hR⟩
    rw [←funext hR]
    exact SourceRoutineTotal.source_total R

theorem source_comp (R S : SourceModel.Routine) :
    ∃ T : SourceModel.Routine,∀ x,SourceModel.value T x=SourceModel.value S (SourceModel.value R x) :=
  total_has_routine _ (SourceRoutineTotal.raw_comp _ _ (SourceRoutineTotal.source_total R) (SourceRoutineTotal.source_total S))

theorem source_pair (R S : SourceModel.Routine) :
    ∃ T : SourceModel.Routine,∀ x,SourceModel.value T x=pairRaw (SourceModel.value R x) (SourceModel.value S x) :=
  wrep_has_routine _ (PCMPairFull.pair _ _ (source_wrep R) (source_wrep S))

theorem wrep_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (f : Word→Word) (hf:WRep f) (a : Word→Word) (ha:Represented U g a) :
    Represented U g (fun x=>f (a x)) := by
  obtain ⟨j,hj⟩:=ha
  have ht:=PCMNativeComplete.nativeKernels.wordComp f _ hf (source_wrep (g j))
  obtain ⟨R,hR⟩:=wrep_has_routine _ ht
  obtain ⟨k,hk⟩:=hg R
  refine ⟨k,U.mono ?_ hj⟩
  intro x hx
  change f (a x)=SourceModel.value (g k) x
  rw [hk,hR,hx]

theorem pair_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (a b : Word→Word) (ha:Represented U g a) (hb:Represented U g b) :
    Represented U g (fun x=>pairRaw (a x) (b x)) := by
  obtain ⟨i,hi⟩:=ha
  obtain ⟨j,hj⟩:=hb
  obtain ⟨R,hR⟩:=source_pair (g i) (g j)
  obtain ⟨k,hk⟩:=hg R
  refine ⟨k,U.mono ?_ (U.inter hi hj)⟩
  intro x hx
  change pairRaw (a x) (b x)=SourceModel.value (g k) x
  rw [hk,hR,hx.1,hx.2]

theorem binary_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (f : Word→Word) (hf:WRep f) (a b : Word→Word)
    (ha:Represented U g a) (hb:Represented U g b) :
    Represented U g (fun x=>f (pairRaw (a x) (b x))) :=
  wrep_closed U g hg f hf _ (pair_closed U g hg a b ha hb)

theorem ternary_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (f : Word→Word) (hf:WRep f) (a b c : Word→Word)
    (ha:Represented U g a) (hb:Represented U g b) (hc:Represented U g c) :
    Represented U g (fun x=>f (pairRaw (a x) (pairRaw (b x) (c x)))) :=
  binary_closed U g hg f hf a _ ha (pair_closed U g hg b c hb hc)

theorem boolean_closed (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (f : Word→Bool) (hf:BRep f) (a : Word→Word) (ha:Represented U g a) :
    Represented U g (fun x=>[f (a x)]) :=
  wrep_closed U g hg _ (PCMNativeComplete.nativeKernels.boolWord f hf) a ha

#print axioms total_has_routine
#print axioms source_wrep
#print axioms wrep_has_routine
#print axioms wrep_iff_source
#print axioms total_iff_source
#print axioms source_comp
#print axioms source_pair
#print axioms wrep_closed
#print axioms pair_closed
#print axioms binary_closed
#print axioms ternary_closed
#print axioms boolean_closed
end ATG.PaperII.SourceNativeClosure
