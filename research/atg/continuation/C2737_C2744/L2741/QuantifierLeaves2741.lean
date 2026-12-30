import FormulaSubClosure2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open ATG.PAResearch.L2709 ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
def exCodeT (t:PATerm):PATerm:=.add (.mul (PATerm.numeral 5) t) (PATerm.numeral 4)
def exCodeM (A:Arithmetic)(t:A.α):A.α:=A.add (A.mul (numM A 5) t) (numM A 4)

-- Direct quantified leaf codes with actual bound-variable substitution
-- guard; only quantifier-free bodies are certified by this relation.
def quantLeaves (u v:PATerm):List PATerm:=
  [impT v (exCodeT u),impT (allT u) v,
   impT (negT v) (negT (allT u)),impT (negT (exCodeT u)) (negT v)]
def quantLeavesD:DFormula:=.ex (.ex (.ex (dand
  (termGuardAt (.var 2)) (dand (subFormAt (.var 2) (.var 1) (.var 0))
    (codeUnionD (.var 3) (quantLeaves (.var 1) (.var 0)))))))
def quantLeavesSigma:Sigma quantLeavesD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (subFormAtSigma _ _ _) (codeUnionSigma _ _)))))
def quantLeavesM (A:Arithmetic)(u v:A.α):List A.α:=
  [impM A v (exCodeM A u),impM A (allM A u) v,
   impM A (negM A v) (negM A (allM A u)),impM A (negM A (exCodeM A u)) (negM A v)]
def QuantLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃w u v,TermGuard A P w∧SubFormGuard A P w u v∧c∈quantLeavesM A u v

theorem quantLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ quantLeavesD↔QuantLeafRel A P (ρ 0):=by
  change (∃w u v,feval A (push v (push u (push w ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,subFormAt_model A P,codeUnion_model]
  change (∃w u v,TermGuard A P w∧SubFormGuard A P w u v∧
    ∃t∈quantLeaves (.var 1) (.var 0),ρ 0=teval A (push v (push u (push w ρ))) t)↔_
  have hmap (w u v:A.α):(quantLeaves (.var 1) (.var 0)).map
     (fun t=>teval A (push v (push u (push w ρ))) t)=quantLeavesM A u v:=rfl
  constructor
  · rintro ⟨w,u,v,hw,hs,t,ht,he⟩
    refine ⟨w,u,v,hw,hs,?_⟩
    rw [←hmap,he]
    exact List.mem_map_of_mem ht
  · rintro ⟨w,u,v,hw,hs,h⟩
    rw [←hmap] at h
    obtain ⟨t,ht,he⟩:=List.mem_map.mp h
    exact ⟨w,u,v,hw,hs,t,ht,he.symm⟩

def quantFormulas (f:DFormula)(t:PATerm):List DFormula:=
  let i:=instAny f t
  [.imp i (.ex f), .imp (.all f) i,
   .imp (.neg i) (.neg (.all f)), .imp (.neg (.ex f)) (.neg i)]

theorem quantFormulas_proven (f:DFormula)(t:PATerm)(g:DFormula)(hg:g∈quantFormulas f t):Nonempty (HilbertPA g):=by
  simp only [quantFormulas,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with h|h|h|h
  · subst g;exact hilbert_ex_intro f t
  · subst g;exact ⟨.all_elim f t⟩
  · subst g;exact hilbert_contra (.all_elim f t)
  · subst g
    obtain ⟨p⟩:=hilbert_ex_intro f t
    exact hilbert_contra p

theorem quantLeaf_standard (c:Nat)(h:QuantLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨w,u,v,hw,hs,hc⟩:=h
  obtain ⟨t,ht⟩:=guard_standard w hw
  rw [←ht] at hs
  obtain ⟨f,hf,hi⟩:=subForm_standard t u v hs
  rw [←hf,←hi] at hc
  have hmap:quantLeavesM StandardNat (gnumDF f) (gnumDF (instAny f t))=(quantFormulas f t).map gnumDF:=rfl
  rw [hmap] at hc
  obtain ⟨g,hg,he⟩:=List.mem_map.mp hc
  exact ⟨g,he,quantFormulas_proven f t g hg⟩

variable (A:Arithmetic.{0})(P:ModelsPA A)

-- Fixed body code formed with the binder variable itself (code 0) and
-- numeral parameters; substitution produces exact paired code for any
-- internal closed witness term. No assumption of PR substitution laws.
theorem fixedTerm_subGuard (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(w:A.α)(t:PATerm):
    SubTermGuard A P w (instantiatedCodeM A (push A.zero σ) t) (instantiatedCodeM A (push w σ) t):=by
  induction t with
  | var i=>
    cases i with
    | zero=>exact subTerm_var A P w
    | succ i=>exact subTerm_const A P w (σ i) (hσ i)
  | zero=>exact subTerm_const A P w (zeroCodeM A) (guard_zero A P)
  | succ t ih=>exact subTerm_succ A P ih
  | add s t ih jh=>exact subTerm_add A P ih jh
  | mul s t ih jh=>exact subTerm_mul A P ih jh

theorem fixedQF_subGuard (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(w:A.α){p:DFormula}(f:QF p):
    SubFormGuard A P w (qfCodeM A (push A.zero σ) f) (qfCodeM A (push w σ) f):=by
  induction f with
  | atom s t=>exact subForm_atom A P (fixedTerm_subGuard A P σ hσ w s) (fixedTerm_subGuard A P σ hσ w t)
  | neg h ih=>exact subForm_neg A P ih
  | imp h g ih jh=>exact subForm_imp A P ih jh

#print axioms quantLeavesSigma
#print axioms quantLeaves_model
#print axioms quantFormulas_proven
#print axioms quantLeaf_standard
#print axioms fixedTerm_subGuard
#print axioms fixedQF_subGuard
end ATG.PAResearch.L2741
