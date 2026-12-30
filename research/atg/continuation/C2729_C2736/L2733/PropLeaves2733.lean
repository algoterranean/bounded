import PropGuardClosure2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open ATG.PAResearch.L2709 ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

theorem contraposition_formula (f g:DFormula):
    Nonempty (HilbertPA (.imp (.imp f g) (.imp (.neg g) (.neg f)))):=by
  obtain ⟨d⟩:=hilbert_dn f
  obtain ⟨i⟩:=hilbert_dni g
  let h:=DFormula.imp f g
  let p:=DFormula.neg (.neg f)
  let q:=DFormula.neg (.neg g)
  have z:HLocal [p,h] q:=.mp (.closed i)
    (.mp (.hyp (by simp [h])) (.mp (.closed d) (.hyp (by simp [p]))))
  obtain ⟨r⟩:=discharge z
  have a:HLocal [h] (.imp (.neg g) (.neg f)):=
    .mp (.closed (.c (.neg g) (.neg f))) r
  obtain ⟨b⟩:=discharge a
  exact local_empty b

theorem implication_eval_formula (f g:DFormula):
    Nonempty (HilbertPA (.imp f (.imp (.imp f g) g))) :=by
  have p:HLocal [.imp f g,f] g:=.mp (.hyp (f:=.imp f g) (by simp)) (.hyp (f:=f) (by simp))
  obtain ⟨q⟩:=discharge p
  obtain ⟨r⟩:=discharge q
  exact local_empty r

theorem implication_false_formula (f g:DFormula):
    Nonempty (HilbertPA (.imp f (.imp (.neg g) (.neg (.imp f g))))) :=by
  obtain ⟨p⟩:=implication_eval_formula f g
  obtain ⟨q⟩:=contraposition_formula (.imp f g) g
  exact hilbert_comp p q

-- All four truth-table proof constructors use only guarded, actually
-- well-formed internal quantifier-free formulas, not assumed checker laws.
def propProofLeaves (u v:PATerm):List PATerm:=
  [impT u (negT (negT u)),
   impT v (impT u v),
   impT (negT u) (impT u v),
   impT u (impT (negT v) (negT (impT u v)))]
def propProofLeavesD:DFormula:=.ex (.ex (dand
  (propGuardAt (.var 1)) (dand (propGuardAt (.var 0))
    (codeUnionD (.var 2) (propProofLeaves (.var 1) (.var 0))))))
def propProofLeavesSigma:Sigma propProofLeavesD:=sigma_ex (sigma_ex
  (sigma_and (propGuardAtSigma _) (sigma_and (propGuardAtSigma _) (codeUnionSigma _ _))))
def propProofLeavesM (A:Arithmetic)(u v:A.α):List A.α:=
  [impM A u (negM A (negM A u)),
   impM A v (impM A u v),
   impM A (negM A u) (impM A u v),
   impM A u (impM A (negM A v) (negM A (impM A u v)))]
def PropProofLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃u v,PropGuard A P u∧PropGuard A P v∧c∈propProofLeavesM A u v

theorem propProofLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ propProofLeavesD↔PropProofLeafRel A P (ρ 0):=by
  change (∃u v,feval A (push v (push u ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,propGuardAt_model A P,codeUnion_model]
  change (∃u v,PropGuard A P u∧PropGuard A P v∧
    ∃t∈propProofLeaves (.var 1) (.var 0),ρ 0=teval A (push v (push u ρ)) t)↔_
  have hmap (u v:A.α):(propProofLeaves (.var 1) (.var 0)).map
     (fun t=>teval A (push v (push u ρ)) t)=propProofLeavesM A u v:=rfl
  constructor
  · rintro ⟨u,v,hu,hv,t,ht,he⟩
    refine ⟨u,v,hu,hv,?_⟩
    rw [←hmap,he]
    exact List.mem_map_of_mem ht
  · rintro ⟨u,v,hu,hv,h⟩
    rw [←hmap] at h
    obtain ⟨t,ht,he⟩:=List.mem_map.mp h
    exact ⟨u,v,hu,hv,t,ht,he.symm⟩
def propProofFormulas (f g:DFormula):List DFormula:=
  [.imp f (.neg (.neg f)),.imp g (.imp f g),
   .imp (.neg f) (.imp f g),.imp f (.imp (.neg g) (.neg (.imp f g)))]
theorem propProofFormulas_proven (f g h:DFormula)(hh:h∈propProofFormulas f g):Nonempty (HilbertPA h):=by
  simp only [propProofFormulas,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with h|h|h|h
  · subst h;exact hilbert_dni f
  · subst h;exact ⟨.k g f⟩
  · subst h;exact hilbert_explosion f g
  · subst h;exact implication_false_formula f g

theorem propProofLeaf_standard (c:Nat)(h:PropProofLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,hu,hv,hc⟩:=h
  obtain ⟨a,ha⟩:=prop_guard_standard u hu
  obtain ⟨b,hb⟩:=prop_guard_standard v hv
  rw [←ha,←hb] at hc
  have hmap:propProofLeavesM StandardNat (gnumDF a) (gnumDF b)=(propProofFormulas a b).map gnumDF:=rfl
  rw [hmap] at hc
  obtain ⟨f,hf,he⟩:=List.mem_map.mp hc
  exact ⟨f,he,propProofFormulas_proven a b f hf⟩

#print axioms contraposition_formula
#print axioms implication_false_formula
#print axioms propProofLeavesSigma
#print axioms propProofLeaves_model
#print axioms propProofFormulas_proven
#print axioms propProofLeaf_standard
end ATG.PAResearch.L2733
