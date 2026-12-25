import PaperIMFVDecisionSyntax
import PaperIMFVReverseProgram

/-! Actual literal input-domain membership of every represented named
MFV source, independently of whether its full evaluation is present. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceModClosure
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATGPaperIIITrace PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1800000

theorem validMFV_standard (F : Bits) (n : NEnv listModel) :
    Eval listModel n (fun _=>F) validMFVFormula↔∃ a,ValidAt a F := by
  unfold validMFVFormula
  change (∃ a≤F.length,Eval listModel (push a n) (fun _=>F) (validAt (free 0) 0))↔_
  have he (a : Nat) : Eval listModel (push a n) (fun _=>F) (validAt (free 0) 0)↔ValidAt a F := by
    have hh:Eval listModel (push a n) (fun _=>F) (validAt (free 0) 0)↔
        Eval listModel (fun _=>a) (fun i=>if i=0 then F else F) (validAt (free 0) 0) := by
      simp [validAt,NativeFormula.and,le,lt,eq,len,bit,all,imp,NativeFormula.not,
        numeral,one,succ,add,mul,free,Eval,evalTerm,push,listModel,eval_natTerm_expanded]
    exact hh.trans (validAt_standard a F F)
  simp_rw [he]
  constructor
  · rintro ⟨a,_,ha⟩;exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩;exact ⟨a,by have:=ha.2.1;omega,ha⟩

theorem named_valid_mfv_los (G : AdviceSeed) (F : AProgram) :
    ValidMFVI (hull G) (namedStr G F)↔
      ∀ᶠ i in (U : Filter Nat),Eval listModel (fun _=>(0:Nat)) (fun _=>sr G F i) validMFVFormula := by
  let N : NR:=fun _ _=>0
  let S : SR:=fun _ i=>sr G F i
  have hn:Nrep N=(emb G).nImage (fun _=>(hull G).zero) := by funext i;rfl
  have hs:Srep S=(emb G).sImage (fun _=>namedStr G F) := by funext i;rfl
  unfold ValidMFVI
  rw [actual_absolute,←hn,←hs,bounded_los]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>Iff.rfl)

theorem actual_named_mfv_valid (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3) (t : (hull G).Num) :
    ValidMFVI (hull G) (namedStr G (sourceFor G q t)) := by
  apply (named_valid_mfv_los G _).mpr
  apply Filter.Eventually.of_forall
  intro i
  rw [sourceFor,namedSourceProg_run G q hq _ .input i,validMFV_standard]
  exact ⟨_,heapWord_valid _⟩

#print axioms validMFV_standard
#print axioms named_valid_mfv_los
#print axioms actual_named_mfv_valid
end
end PaperI.MFV
