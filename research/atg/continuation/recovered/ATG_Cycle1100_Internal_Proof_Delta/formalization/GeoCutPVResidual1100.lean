import GeoCutPVInternalCaps1100

/-! All previously separate geometric local-search correctness premises
    except the actual acceptance equality now follow from the intrinsic
    PV defining axioms. The original closed Γ and minimum instance are
    unchanged. The precise remaining universal premise is exposed. -/
namespace ATG.GeoCutPVResidual1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVInternalCaps1100
open ATG.GeoCutPVSentence1099 ATG.GeoCutPVVerify1099 ATG.GeoCutPVNeighbor1099
open ATG.GeoCutPVCost1099 ATG.GeoLOCBoundedMin1098
noncomputable section
set_option maxHeartbeats 3000000

def residualLaw : Form 3:=.all (.imp (.le (.var 0) (weaken candidateBound))
  (.imp (.le (candidateTerm C) (replacedTerm C Ntight))
    (.eq (replacedTerm R Lcap) (weaken one))))
def closedResidual : Form 0:=close3 residualLaw

theorem residual_sem (M:Structure)(x:Env M 3):Holds M x residualLaw↔
    ∀ s:M.Carrier,M.le s (value M candidateBound x)→
      M.le (M.func C (extend s x)) (M.func C (extend (M.func Ntight (extend s x)) x))→
      M.func R (extend (M.func Lcap (extend s x)) x)=value M one x:=by
  simp only [residualLaw,Holds,value_weaken,candidate_value,replaced_value,value]
  rfl

theorem residual_standard (x:Env standardStructure 3):Holds standardStructure x residualLaw:=by
  apply (residual_sem standardStructure x).mpr
  let a:Nat:=x 0;let n:Nat:=x 1;let q:Nat:=x 2
  have hx:x=![a,n,q]:=by funext j; fin_cases j <;> rfl
  rw [hx]
  have hB:value standardStructure candidateBound ![a,n,q]=(2^a.size:Nat):=by
    rw [standard_value]; change 2^(a.size*Nat.size 1)=_; simp
  have h1:value standardStructure one ![a,n,q]=(1:Nat):=rfl
  rw [hB,h1]
  intro s hs hmin
  change Nat at s
  change s≤2^a.size at hs
  change evalCode (reorder costCode) ![s,a,n,q]≤evalCode (reorder costCode) ![evalCode (reorder tightNextCode) ![s,a,n,q],a,n,q] at hmin
  simp only [reorder_eval] at hmin
  rw [tightNext_exact _ _ _ _ hs] at hmin
  change evalCode (reorder cutVerifierCode) ![evalCode (reorder cappedLiftCode) ![s,a,n,q],a,n,q]=1
  simp only [reorder_eval,cappedLift_exact]
  exact liftCode_accept _ _ _ _ hmin

theorem closedResidual_standard:Holds standardStructure Fin.elim0 closedResidual:=by
  intro q n a
  exact residual_standard _

/-- The original literal minimum instance yields the original goal from
    only the residual correctness law, using actual PV axioms for all bounds. -/
theorem residual_min_implies_goal (M:Structure)(hAx:AxModel M)(x:Env M 3)
    (hR:Holds M x residualLaw)(hMin:Holds M x literalMinimum):Holds M x literalGoal:=by
  have hs:M.le (value M z x) (value M candidateBound x):=seed_model M hAx x
  have hC:∀ s:M.Carrier,M.le s (value M candidateBound x)→M.le (M.func C (extend s x)) (value M valueBound x):=
    fun s _=>cost_model_unconditional M hAx x s
  have hN:∀ s:M.Carrier,M.le s (value M candidateBound x)→M.le (M.func Ntight (extend s x)) (value M candidateBound x):=
    fun s _=>tight_bound_reordered M hAx x s
  apply min_implies_rank M x candidateBound valueBound candidateBound Ntight C R hMin ⟨value M z x,hs⟩ hN hC
  intro s hs hopt
  refine ⟨M.func Lcap (extend s x),lift_bound_reordered M hAx x s,?_⟩
  exact (residual_sem M x).mp hR s hs hopt

/-- Original closed Γ; not a reformulation or a weaker local search relation.
    The only unproved universal arithmetic fact is the acceptance law. -/
theorem residual_min_implies_cutStatement (M:Structure)(hAx:AxModel M)
    (hR:Holds M Fin.elim0 closedResidual)(hMin:Holds M Fin.elim0 closedMin):
    Holds M Fin.elim0 cutStatement:=by
  intro q n a
  let x:=extend a (extend n (extend q (Fin.elim0:Env M 0)))
  have hgoal:=residual_min_implies_goal M hAx x (hR q n a) (hMin q n a)
  obtain ⟨w,hw,hv⟩:=(rankTotal_sem M x candidateBound R).mp hgoal
  have he: M.func R (extend w x)=value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend w x):=reorder_model M hAx x w
  have hb:value M (sh (.var 1) one) (extend w x)=value M candidateBound x:=
    bound_reorder M (extend w x) x 1 0 rfl
  refine ⟨w,?_,?_⟩
  · change M.le w (value M (sh (.var 1) one) (extend w x)); rwa [hb]
  · change value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend w x)=value M one (extend w x)
    rw [←he,hv,value_one_const M x (extend w x)]

#print axioms closedResidual_standard
#print axioms residual_min_implies_cutStatement
end
end ATG.GeoCutPVResidual1100
