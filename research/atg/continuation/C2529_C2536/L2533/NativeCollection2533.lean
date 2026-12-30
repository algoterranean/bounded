import MarkerPA2533
import FiniteChoice2533
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

theorem expanded_teval (ρ:A.Env) (t:PATerm) :
    Arithmetic.teval E ρ t=Arithmetic.teval A ρ t := by
  induction t <;> simp_all [Arithmetic.teval,expanded]

theorem expanded_envT (ρ:A.Env) (s:TS) :
    Arithmetic.envT E ρ s=Arithmetic.envT A ρ s := by
  funext i; exact expanded_teval A P ρ (s i)

theorem actual_full_PA_model (p:FullFormula) (n s:TS) (ρ:A.Env) :
    feval A ρ (fullD n s p) ↔
    Holds M (Arithmetic.envT A ρ n) (Arithmetic.envT A ρ s) p := by
  have h:=fullD_model_actual_words E (expanded_base A C) (expanded_beta A C)
      (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C) p n s ρ
  rw [expanded_envT A P ρ n,expanded_envT A P ρ s] at h
  exact (feval_expanded A C ρ (fullD n s p)).symm.trans h

-- Generic literal old-language family collection, preserving every formula.
theorem actual_native_collect (p:FullFormula) (n s:TS) (ρ:A.Env) (N:A.α)
    (total:∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) n)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) s) p) :
    ∃a b,∀i,ltP A i N→Holds M
      (Arithmetic.envT A (Arithmetic.push (beta E a b i) (Arithmetic.push i ρ)) n)
      (Arithmetic.envT A (Arithmetic.push (beta E a b i) (Arithmetic.push i ρ)) s) p := by
  obtain ⟨a,b,h⟩:=actual_PA_collect A P (fullD n s p) ρ N
    (fun i hi=>by
      obtain ⟨w,hw⟩:=total i hi
      exact ⟨w,(actual_full_PA_model A P p n s _).mpr hw⟩)
  exact ⟨a,b,fun i hi=>(actual_full_PA_model A P p n s _).mp (h i hi)⟩

-- A finite internal (possibly nonstandard) list of SAT assignments on all
-- satisfiable inputs below the given number bound; no assignment is demanded
-- for an internally UNSAT input. This uses exactly ordinaryRawVerifierFormula.
def assignmentP : FullFormula :=
  .implies (.someS (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0)
      ordinaryRawVerifierFormula)))
    (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 0 else 1) ordinaryRawVerifierFormula))

theorem assignmentP_sem (n:NEnv M) (s:SEnv M) :
    Holds M n s assignmentP ↔
      (OrdinarySatI M (s 0) → Eval M (fun _=>(M).zero)
        (rawInputs M (s 0) (s 1)) ordinaryRawVerifierFormula) := by
  unfold assignmentP
  change (Holds M n s ordinaryRawSatFull→
     Eval M n s (subBound (fun _=>.zero) (fun i=>if i=0 then 0 else 1)
         ordinaryRawVerifierFormula))↔_
  rw [ordinaryRawSatFull_sem,eval_subBound]
  have hs : subSEnv M s (fun i=>if i=0 then 0 else 1)=rawInputs M (s 0) (s 1) := by
    funext i; by_cases h:i=0 <;> simp [subSEnv,rawInputs,Function.comp_def,h]
  rw [hs]
  rfl

theorem actual_PA_SAT_assignment_roster (N:A.α) :
    ∃a b,∀i,ltP A i N→OrdinarySatI M i →
      Eval M (fun _=>A.zero) (rawInputs M i (beta E a b i)) ordinaryRawVerifierFormula := by
  let ρ:A.Env := fun _=>A.zero
  let ns:TS := fun _=>.zero
  let ss:TS := fun j=>if j=0 then .var 1 else .var 0
  have htotal : ∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) ns)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ)) ss) assignmentP := by
    intro i _
    classical
    by_cases hi:OrdinarySatI M i
    · obtain ⟨w,hw⟩:=hi
      refine ⟨w,(assignmentP_sem A P _ _).mpr (fun _=>?_ )⟩
      exact hw
    · refine ⟨A.zero,(assignmentP_sem A P _ _).mpr (fun hs=>False.elim (hi hs))⟩
  obtain ⟨a,b,h⟩:=actual_native_collect A P assignmentP ns ss ρ N htotal
  exact ⟨a,b,fun i hi hs=>(assignmentP_sem A P _ _).mp (h i hi) hs⟩

#print axioms actual_full_PA_model
#print axioms actual_native_collect
#print axioms assignmentP_sem
#print axioms actual_PA_SAT_assignment_roster
end ATG.PAResearch.L2533
