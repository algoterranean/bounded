import Formation2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2669 ATG.PAResearch.L2709
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- A new depth-aware guard for arbitrary formula syntax, via an actual
-- paired substitution trace with dummy closed zero witness.
def AnyFormGuard (A:Arithmetic.{0})(P:ModelsPA A)(u:A.α):Prop:=
  ∃v,DepthFormGuard A P A.zero (zeroCodeM A) u v
def anyFormAt (u:PATerm):DFormula:=.ex (depthFormAt .zero zeroCodeT (liftT u) (.var 0))
def anyFormAtSigma (u:PATerm):Sigma (anyFormAt u):=sigma_ex (depthFormAtSigma _ _ _ _)
theorem anyForm_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(u:PATerm):
    feval A ρ (anyFormAt u)↔AnyFormGuard A P (teval A ρ u):=by
  change (∃v,feval A (push v ρ) (depthFormAt .zero zeroCodeT (liftT u) (.var 0)))↔_
  simp only [depthFormAt_model A P,Arithmetic.liftT_eval]
  rfl

def genPropD:DFormula:=.ex (.ex (dand (anyFormAt (.var 1))
  (dand (anyFormAt (.var 0)) (codeUnionD (.var 2) (propProofLeaves (.var 1) (.var 0))))))
def genPropSigma:Sigma genPropD:=sigma_ex (sigma_ex
  (sigma_and (anyFormAtSigma _) (sigma_and (anyFormAtSigma _) (codeUnionSigma _ _))))
def GenPropRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃u v,AnyFormGuard A P u∧AnyFormGuard A P v∧c∈propProofLeavesM A u v

theorem genProp_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ genPropD↔GenPropRel A P (ρ 0):=by
  change (∃u v,feval A (push v (push u ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,anyForm_model A P,codeUnion_model]
  change (∃u v,AnyFormGuard A P u∧AnyFormGuard A P v∧
    ∃t∈propProofLeaves (.var 1) (.var 0),ρ 0=teval A (push v (push u ρ)) t)↔_
  have hm (u v:A.α):(propProofLeaves (.var 1) (.var 0)).map (fun t=>teval A (push v (push u ρ)) t)=propProofLeavesM A u v:=rfl
  constructor
  · rintro ⟨u,v,hu,hv,t,ht,he⟩;refine ⟨u,v,hu,hv,?_⟩
    rw [←hm,he];exact List.mem_map_of_mem ht
  · rintro ⟨u,v,hu,hv,h⟩;rw [←hm] at h
    obtain ⟨t,ht,he⟩:=List.mem_map.mp h
    exact ⟨u,v,hu,hv,t,ht,he.symm⟩

-- Common exact leaves sharing one closed term and one arbitrary
-- depth-aware body/instance pair (not QF-restricted).
def genQuantCodes (w f g:PATerm):List PATerm:=quantLeaves f g++boundedLeaves w f g++[boundedDualT w f]
def genQuantCodesM (A:Arithmetic)(w f g:A.α):List A.α:=quantLeavesM A f g++boundedLeavesM A w f g++[boundedDualM A w f]
def genQuantD:DFormula:=.ex (.ex (.ex (dand (termGuardAt (.var 2))
  (dand (depthFormAt .zero (.var 2) (.var 1) (.var 0))
    (codeUnionD (.var 3) (genQuantCodes (.var 2) (.var 1) (.var 0)))))))
def genQuantSigma:Sigma genQuantD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (depthFormAtSigma _ _ _ _) (codeUnionSigma _ _)))))
def GenQuantRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃w f g,TermGuard A P w∧DepthFormGuard A P A.zero w f g∧c∈genQuantCodesM A w f g
theorem genQuant_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ genQuantD↔GenQuantRel A P (ρ 0):=by
  change (∃w f g,feval A (push g (push f (push w ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,depthFormAt_model A P,codeUnion_model]
  change (∃w f g,TermGuard A P w∧DepthFormGuard A P A.zero w f g∧
    ∃t∈genQuantCodes (.var 2) (.var 1) (.var 0),ρ 0=teval A (push g (push f (push w ρ))) t)↔_
  have hm (w f g:A.α):(genQuantCodes (.var 2) (.var 1) (.var 0)).map (fun t=>teval A (push g (push f (push w ρ))) t)=genQuantCodesM A w f g:=rfl
  constructor
  · rintro ⟨w,f,g,hw,hs,t,ht,he⟩;refine ⟨w,f,g,hw,hs,?_⟩
    rw [←hm,he];exact List.mem_map_of_mem ht
  · rintro ⟨w,f,g,hw,hs,h⟩;rw [←hm] at h
    obtain ⟨t,ht,he⟩:=List.mem_map.mp h
    exact ⟨w,f,g,hw,hs,t,ht,he.symm⟩

def genWitnessD:DFormula:=.ex (.ex (.ex (.ex (dand
  (termGuardAt (.var 3)) (dand (termGuardAt (.var 2)) (dand (depthFormAt .zero (.var 3) (.var 1) (.var 0))
    (codeUnionD (.var 4) (witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0)))))))))
def genWitnessSigma:Sigma genWitnessD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _) (sigma_and (depthFormAtSigma _ _ _ _) (codeUnionSigma _ _)))))))
def GenWitnessRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃w t f g,TermGuard A P w∧TermGuard A P t∧DepthFormGuard A P A.zero w f g∧c∈witnessLeavesM A w t f g
theorem genWitness_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ genWitnessD↔GenWitnessRel A P (ρ 0):=by
  change (∃w t f g,feval A (push g (push f (push t (push w ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,depthFormAt_model A P,codeUnion_model]
  change (∃w t f g,TermGuard A P w∧TermGuard A P t∧DepthFormGuard A P A.zero w f g∧
    ∃x∈witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0),ρ 0=teval A (push g (push f (push t (push w ρ)))) x)↔_
  have hm (w t f g:A.α):(witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0)).map
      (fun x=>teval A (push g (push f (push t (push w ρ)))) x)=witnessLeavesM A w t f g:=rfl
  constructor
  · rintro ⟨w,t,f,g,hw,ht,hs,x,hx,he⟩;refine ⟨w,t,f,g,hw,ht,hs,?_⟩
    rw [←hm,he];exact List.mem_map_of_mem hx
  · rintro ⟨w,t,f,g,hw,ht,hs,h⟩;rw [←hm] at h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp h
    exact ⟨w,t,f,g,hw,ht,hs,x,hx,he.symm⟩

def generalLeafD:DFormula:=dor genPropD (dor genQuantD genWitnessD)
def generalLeafSigma:Sigma generalLeafD:=sigma_or genPropSigma (sigma_or genQuantSigma genWitnessSigma)
def GeneralLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  GenPropRel A P c∨GenQuantRel A P c∨GenWitnessRel A P c
theorem generalLeaf_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ generalLeafD↔GeneralLeafRel A P (ρ 0):=by
  simp only [generalLeafD,GeneralLeafRel,Arithmetic.dor_eval,genProp_model A P,genQuant_model A P,genWitness_model A P]

#print axioms generalLeaf_model
#print axioms generalLeafSigma
end ATG.PAResearch.L2773
