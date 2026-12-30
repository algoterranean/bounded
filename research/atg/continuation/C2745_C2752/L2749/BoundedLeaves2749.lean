import QFCollection2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2589 ATG.PAResearch.L2669 ATG.PAResearch.L2709
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Actual historical code of dallBelow t f for a CLOSED bound-term code t.
-- dlt(var0,liftT t) entails an existential over a fresh difference witness;
-- its inner x is var1 (code 5) and difference is var0 (code 0).
def ltBodyT (t:PATerm):PATerm:=exCodeT (eqCodeT
  (addCodeT (PATerm.numeral 5) (succCodeT .zero)) t)
def boundedAllT (t f:PATerm):PATerm:=negT (exCodeT (negT (impT (ltBodyT t) (negT (negT f)))))
def ltBodyM (A:Arithmetic)(t:A.α):A.α:=exCodeM A (eqCodeM A
  (addCodeM A (numM A 5) (succCodeM A A.zero)) t)
def boundedAllM (A:Arithmetic)(t f:A.α):A.α:=negM A (exCodeM A (negM A (impM A (ltBodyM A t) (negM A (negM A f)))))

theorem boundedAll_eval (A:Arithmetic)(ρ:A.Env)(t f:PATerm):
    teval A ρ (boundedAllT t f)=boundedAllM A (teval A ρ t) (teval A ρ f):=rfl

theorem boundedAll_standard (t:PATerm)(f:DFormula)(ht:ClosedTerm t):
    boundedAllM StandardNat (gnumTerm t) (gnumDF f)=gnumDF (dallBelow t f):=by
  simp only [dallBelow,dexBelow,dlt,closed_lift ht]
  rfl

-- The precise missing derived Hilbert schemas. Semantic validity of these
-- exact formulas is unconditional in every actual literal PA model.
-- The semantic proof is not itself a kernel-certified Hilbert derivation.
theorem bound_base_valid (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(ρ:A.Env):
    feval A ρ (dallBelow .zero f):=by
  rw [pure_dall A P]
  intro i hi
  exact False.elim (not_lt_zero A (core_of_literal_PA A P) i hi)

theorem bound_step_valid (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(t:PATerm)(ρ:A.Env):
    feval A ρ (.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f))):=by
  change feval A ρ (dallBelow t f)→feval A ρ (instAny f t)→feval A ρ (dallBelow (.succ t) f)
  rw [pure_dall A P,pure_dall A P,instAny_eval]
  intro h1 h2 i hi
  have hh:ltP A i (A.succ (teval A ρ t)):=hi
  rcases (lt_succ_cases A (core_of_literal_PA A P) i (teval A ρ t)).mp hh with h|rfl
  · exact h1 i h
  · exact h2

-- New leaves have exact paired body/instance guard plus closed bound term;
-- base is code of ∀x<0 f, step is exact ∀x<t f → (f(t)→∀x<S(t) f).
def boundedLeaves (t f g:PATerm):List PATerm:=
  [boundedAllT zeroCodeT f,
   impT (boundedAllT t f) (impT g (boundedAllT (succCodeT t) f))]
def boundedLeavesD:DFormula:=.ex (.ex (.ex (dand
  (termGuardAt (.var 2)) (dand (subFormAt (.var 2) (.var 1) (.var 0))
    (codeUnionD (.var 3) (boundedLeaves (.var 2) (.var 1) (.var 0)))))))
def boundedLeavesSigma:Sigma boundedLeavesD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (subFormAtSigma _ _ _) (codeUnionSigma _ _)))))
def boundedLeavesM (A:Arithmetic)(t f g:A.α):List A.α:=
  [boundedAllM A (zeroCodeM A) f,
   impM A (boundedAllM A t f) (impM A g (boundedAllM A (succCodeM A t) f))]
def BoundedLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃t f g,TermGuard A P t∧SubFormGuard A P t f g∧c∈boundedLeavesM A t f g

theorem boundedLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ boundedLeavesD↔BoundedLeafRel A P (ρ 0):=by
  change (∃t f g,feval A (push g (push f (push t ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,subFormAt_model A P,codeUnion_model]
  change (∃t f g,TermGuard A P t∧SubFormGuard A P t f g∧
    ∃x∈boundedLeaves (.var 2) (.var 1) (.var 0),ρ 0=teval A (push g (push f (push t ρ))) x)↔_
  have hmap (t f g:A.α):(boundedLeaves (.var 2) (.var 1) (.var 0)).map
     (fun x=>teval A (push g (push f (push t ρ))) x)=boundedLeavesM A t f g:=rfl
  constructor
  · rintro ⟨t,f,g,ht,hs,x,hx,he⟩
    refine ⟨t,f,g,ht,hs,?_⟩
    rw [←hmap,he]
    exact List.mem_map_of_mem hx
  · rintro ⟨t,f,g,ht,hs,h⟩
    rw [←hmap] at h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp h
    exact ⟨t,f,g,ht,hs,x,hx,he.symm⟩

def SemValid (f:DFormula):Prop:=∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ f

theorem boundedLeaf_standard_valid (c:Nat)(h:BoundedLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧SemValid f:=by
  obtain ⟨u,v,w,hu,hs,hc⟩:=h
  obtain ⟨t,ht,⟨hct⟩⟩:=guard_standard_closed u hu
  rw [←ht] at hs
  obtain ⟨f,hf,hi⟩:=subForm_standard t v w hs
  simp only [boundedLeavesM,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with he|he
  · refine ⟨dallBelow .zero f,?_,(fun A P ρ=>bound_base_valid A P f ρ)⟩
    rw [he,←hf]
    exact (boundedAll_standard .zero f .zero).symm
  · refine ⟨.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f)),?_,
      (fun A P ρ=>bound_step_valid A P f t ρ)⟩
    rw [←impM_std,←impM_std,he,←ht,←hf,←hi,←boundedAll_standard t f hct,←boundedAll_standard (.succ t) f (.succ hct)]
    rfl

-- Only these two exact schemas require an actual syntactic derivation.
-- Explicit hypothesis, NOT asserted machine-proved via semantic validity.
def BoundedSchemaHilbert : Prop:=
  (∀f:DFormula,Nonempty (HilbertPA (dallBelow .zero f))) ∧
  (∀f:DFormula,∀t:PATerm,ClosedTerm t→
    Nonempty (HilbertPA (.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f)))))

theorem boundedLeaf_standard_hilbert (H:BoundedSchemaHilbert)(c:Nat)
    (h:BoundedLeafRel StandardNat StandardNat_PA c):∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,w,hu,hs,hc⟩:=h
  obtain ⟨t,ht,⟨hct⟩⟩:=guard_standard_closed u hu
  rw [←ht] at hs
  obtain ⟨f,hf,hi⟩:=subForm_standard t v w hs
  simp only [boundedLeavesM,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with he|he
  · refine ⟨dallBelow .zero f,?_,H.1 f⟩
    rw [he,←hf]
    exact (boundedAll_standard .zero f .zero).symm
  · refine ⟨.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f)),?_,H.2 f t hct⟩
    rw [←impM_std,←impM_std,he,←ht,←hf,←hi,←boundedAll_standard t f hct,←boundedAll_standard (.succ t) f (.succ hct)]
    rfl

#print axioms boundedAll_standard
#print axioms bound_base_valid
#print axioms bound_step_valid
#print axioms boundedLeaves_model
#print axioms boundedLeaf_standard_valid
#print axioms boundedLeaf_standard_hilbert
end ATG.PAResearch.L2749
