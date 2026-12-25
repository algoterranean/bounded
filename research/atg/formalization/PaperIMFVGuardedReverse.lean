import PaperIMFVHostRead
import PaperIMFVHostParameters

/-! Exact guarded model reverse interface. The actual standard reverse
array is now proved from a supplied prefix via endpoint lookups.
Represented production of this array (the numeric path metadata program
for all output addresses) is the one retained hypothesis here. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceModClosure
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATGPaperIIIModSyntax PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1800000

theorem named_mfv_positive_los (G : AdviceSeed) (F Y : AProgram) :
    Eval (hull G) (fun _=>(hull G).zero) (fun i=>if i=0 then namedStr G F else namedStr G Y) mfvPositiveFormula ↔
    ∀ᶠ i in (U : Filter Nat),Eval listModel (fun _=>(0:Nat)) (fun j=>if j=0 then sr G F i else sr G Y i) mfvPositiveFormula := by
  let N : NR:=fun _ _=>0
  let S : SR:=fun j i=>if j=0 then sr G F i else sr G Y i
  have hn : Nrep N=(emb G).nImage (fun _=>(hull G).zero) := by funext j;rfl
  have hs : Srep S=(emb G).sImage (fun j=>if j=0 then namedStr G F else namedStr G Y) := by
    funext j
    by_cases hj:j=0 <;> simp [Srep,S,HullEmbedding.sImage,emb,namedStr,sDen,hj]
  rw [actual_absolute,←hn,←hs,bounded_los]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>Iff.rfl)

theorem guarded_prefix_implies_mfv_if_reverse_named (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3)
    (t : (hull G).Num) (F : AProgram) (h g : Nat→Nat)
    (hm : ∀ᶠ i in (U : Filter Nat),
      (nr G (nName G t) i+1)*q<2^(g i)∧
      sr G F i=heapWord (mfvHost q (trim (G.input i)) (nr G (nName G t) i) (h i) (g i)))
    (hproduce:∀ Z : AProgram,∃ W : AProgram,∀ᶠ i in (U : Filter Nat),
      sr G W i=reverseHeapArray q (sr G Z i) (nr G (nName G t) i) (h i) (g i)) :
    MPrefix G q t→PosMFV (hull G) (namedStr G F) := by
  rintro ⟨Z,hZ⟩
  let Za:=sName G Z
  obtain ⟨W,hW⟩:=hproduce Za
  refine ⟨namedStr G W,(named_mfv_positive_los G F W).mpr ?_⟩
  have hl:=(prefix_los G q (by omega) t Z).mp hZ
  apply (hm.and (hl.and hW)).mono
  rintro i ⟨⟨hg,hF⟩,hmod,hW⟩
  rw [hF,hW]
  obtain ⟨hE,hRoot⟩:=reverseHeapArray_positive q hq (nr G (nName G t) i)
    (trim (G.input i)) (sr G Za i) hmod (h i) (g i) hg
  exact ⟨(mfvEval_standard _ _ _).mpr ⟨_,hE⟩,hRoot⟩

#print axioms named_mfv_positive_los
#print axioms guarded_prefix_implies_mfv_if_reverse_named
end
end PaperI.MFV
