import PaperIMFVReadProgram
import PaperIMFVPrefixRead
import GuardedAdviceModClosure

/-! If the actual prescribed MFV heap word is represented in the
guarded hull, any represented full evaluation supplies the genuine
modular prefix by bounded copy. No assertion of represented source
construction is hidden in this implication. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceModClosure
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATGPaperIIIModSyntax PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 2000000

def PosMFV (M : Model) (F : M.Str) : Prop :=
  ∃ Y : M.Str,Eval M (fun _=>M.zero) (fun i=>if i=0 then F else Y) mfvPositiveFormula

theorem named_mfv_los (G : AdviceSeed) (F Y : AProgram) :
    Eval (hull G) (fun _=>(hull G).zero) (fun i=>if i=0 then namedStr G F else namedStr G Y) mfvEvalFormula ↔
    ∀ᶠ i in (U : Filter Nat),Eval listModel (fun _=>(0:Nat)) (fun j=>if j=0 then sr G F i else sr G Y i) mfvEvalFormula := by
  let N : NR:=fun _ _=>0
  let S : SR:=fun j i=>if j=0 then sr G F i else sr G Y i
  have hn : Nrep N=(emb G).nImage (fun _=>(hull G).zero) := by funext j;rfl
  have hs : Srep S=(emb G).sImage (fun j=>if j=0 then namedStr G F else namedStr G Y) := by
    funext j
    by_cases hj:j=0 <;> simp [Srep,S,HullEmbedding.sImage,emb,namedStr,sDen,hj]
  rw [actual_absolute,←hn,←hs,bounded_los]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>Iff.rfl)

theorem guarded_mfv_implies_prefix (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3)
    (t : (hull G).Num) (P F : AProgram) (h g : Nat→Nat)
    (hm : ∀ᶠ i in (U : Filter Nat),
      nr G P i=2^(g i)∧nr G (nName G t) i≤2^(h i)∧
      (nr G (nName G t) i+1)*q<2^(g i)∧
      sr G F i=heapWord (mfvHost q (trim (G.input i)) (nr G (nName G t) i) (h i) (g i))) :
    PosMFV (hull G) (namedStr G F)→MPrefix G q t := by
  rintro ⟨Y,hY⟩
  let Ya:=sName G Y
  have hrec : Eval (hull G) (fun _=>(hull G).zero)
      (fun j=>if j=0 then namedStr G F else namedStr G Ya) mfvEvalFormula := by
    unfold Ya
    rw [PaperI.HardNative.namedStr_name]
    exact hY.1
  have hl:=(named_mfv_los G F Ya).mp hrec
  let A:=mfvReadProg q (nName G t) P Ya
  let Z:=namedStr G A
  refine ⟨Z,(prefix_los G q (by omega) t Z).mpr ?_⟩
  apply (hm.and (hl.and (named_sr_equiv G A))).mono
  rintro i ⟨⟨hp,ht,hg,hF⟩,he,hZ⟩
  rw [hF] at he
  obtain ⟨a,ha⟩:=(mfvEval_standard _ _ _).mp he
  have hvalid:=heapWord_valid (mfvHost q (trim (G.input i)) (nr G (nName G t) i) (h i) (g i))
  have ha':a=2^(3*h i+g i) := by have h1:=ha.1.2.1;have h2:=hvalid.2.1;omega
  rw [ha'] at ha
  rw [hZ,mfvReadProg_run,hp]
  exact host_extract_modLocal q hq (trim (G.input i)) (nr G (nName G t) i) (h i) (g i) ht hg (sr G Ya i) ha

#print axioms named_mfv_los
#print axioms guarded_mfv_implies_prefix
end
end PaperI.MFV
