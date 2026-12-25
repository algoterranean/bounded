import PaperIDFAReversal
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def RUN (M : Model) : Prop := ∀ m s D0 D1 A,
  Valid M m s D0 D1 A→∀ h X,M.le (M.length X) h→∃ H,
    RunI M m s h D0 D1 H (fun t=>M.bit t X)

def rawChecked : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else .var 0)
  (fun i=>if i=0 then 4 else if i=1 then 3 else if i=2 then 0 else 1)
  rawRunFormula)

def RUNFormula : FullFormula :=
  .allN (.allN (.allS (.allS (.allS (.implies promiseValid
    (.allN (.allS (.implies (.bounded (.le (.length 0) (.var 0))) (.someS rawChecked)))))))))

theorem rawChecked_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s rawChecked↔
      RunI M (n 2) (n 1) (n 0) (s 4) (s 3) (s 0) (fun t=>M.bit t (s 1)) := by
  simp only [rawChecked,Holds,eval_subBound,rawrun_sem]
  rfl

theorem run_sentence_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s RUNFormula↔RUN M := by
  simp only [RUNFormula,Holds,promiseValid_sem,rawChecked_sem,Eval,evalTerm,push,RUN]

theorem promise_run_of_run (M : Model) (B : Satisfies M V0.Axiom) (R : RUN M)
    {m s a b : M.Num} {D0 D1 A : M.Str} (hv : Valid M m s D0 D1 A) :
    ∃ H,PRun M m s a b D0 D1 H := by
  let p : Formula := .le (.var 1) (.var 0)
  obtain ⟨X,hX,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B p (fun _=>a) (fun _=>A) (M.add a b)
  obtain ⟨H,hH⟩:=R m s D0 D1 A hv (M.add a b) X hX
  refine ⟨H,hH.1,hH.2.1,hH.2.2.1,?_⟩
  intro t ht u hu v hvv hU hV
  have hB:=hBits t ht
  have hE:=hH.2.2.2 t ht u hu v hvv hU hV
  exact ⟨fun hc=>hE.1 (hB.mpr hc),fun hc=>hE.2 (fun h=>hc (hB.mp h))⟩

theorem run_and_php_imply_wfin (M : Model) (B : Satisfies M V0.Axiom)
    (R : RUN M) (P : PHP M) : WFin M := by
  classical
  intro m s D0 D1 A hv
  let F:=basic_facts M B (fun _=>A)
  obtain ⟨H,hH⟩:=promise_run_of_run M B R (a:=m) (b:=m) hv
  by_cases hAcc:Accept M m (M.add m m) A H
  · have hOH : ∀ i,M.le i m→OneHot M m i H :=
      fun i hi=>hH.2.2.1 i (le_trans F B (fun _=>A) _ _ _ hi (F.B8 _ _))
    obtain ⟨i,j,r,hi,hj,hij,hr,hri,hrj⟩:=P m H hOH
    obtain ⟨a,K,ha,hK,hAcc'⟩:=splice_correct F B (fun _=>A) hv hH hi hj hij hr hri hrj hAcc
    exact ⟨a,m,K,ha.1,le_refl F _,hK,fun h=>ha.2 (h.mp hAcc')⟩
  · exact ⟨m,m,H,le_refl F _,le_refl F _,hH,fun h=>hAcc (h.mpr rfl)⟩

#print axioms rawChecked_sem
#print axioms run_sentence_sem
#print axioms promise_run_of_run
#print axioms run_and_php_imply_wfin
end
end PaperI.RelDFA
