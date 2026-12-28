import GeoCutPVModelEnergy1104

/-! The single residual acceptance law from C1100, now proved in every
model of the actual binary PV axioms plus the indicated induction schemas. -/
namespace ATG.GeoCutPVModelResidual1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVCompare
open ATG.GeoCutPVVerify1099 ATG.GeoCutPVIncident1099 ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVInternalCaps1100 ATG.GeoCutPVResidual1100
open ATG.GeoCutPVSentence1099 ATG.GeoLOCBoundedMin1098
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelSumBound1103
open ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelRank1103 ATG.GeoCutPVModelLift1103
open ATG.GeoCutPVModelFlip1104 ATG.GeoCutPVModelBest1104 ATG.GeoCutPVModelCostPrefix1104 ATG.GeoCutPVModelEnergy1104
open ATG.GeoSISPVForall1097
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

theorem cost_min_incM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n)
    (hm:M.le (scoreM M q n a s) (scoreM M q n a (flipM M a v s))):
    M.le (incM M q n a (corrM M n a s) v (zeroM M)) (incM M q n a (corrM M n a s) v (oneM M)):=by
  let c:=scoreM M q n a s
  let z:=incM M q n a (corrM M n a s) v (zeroM M)
  let o:=incM M q n a (corrM M n a s) v (oneM M)
  have he:=exact_energyM M h hi hb q n a s v H hv
  have hh:=add_monoM M h hi hb hm (le_reflM M h hi z)
  change M.le (addM M c z) (addM M (scoreM M q n a (flipM M a v s)) z) at hh
  change addM M c o=addM M (scoreM M q n a (flipM M a v s)) z at he
  rw [←he,add_commM M h hi c z,add_commM M h hi c o] at hh
  exact (add_order_cancel_rightM M h hi z o c).mp hh

theorem localRow_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i:M.Carrier):
    value M localRowT (extend i ![q,n,a,w])=if M.le (incM M q n a w i (zeroM M)) (incM M q n a w i (oneM M)) then oneM M else zeroM M:=by
  unfold localRowT
  rw [leT_correctM M h hi hb]
  have hz:value M (.app incidentCode ![.var 1,.var 2,.var 3,.var 4,.var 0,z]) (extend i ![q,n,a,w])=incM M q n a w i (zeroM M):=by
    change M.func incidentCode _=_;congr 1;funext j;fin_cases j <;>first | rfl | exact value_zM M _
  have ho:value M (.app incidentCode ![.var 1,.var 2,.var 3,.var 4,.var 0,one]) (extend i ![q,n,a,w])=incM M q n a w i (oneM M):=by
    change M.func incidentCode _=_;congr 1;funext j;fin_cases j <;>first | rfl | exact value_oneM M _
  rw [hz,ho]

theorem localT_from_minM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier)
    (H:LegalCutM M q n a)
    (hm:∀ v,ltM M v n→M.le (scoreM M q n a s) (scoreM M q n a (flipM M a v s))):
    value M localT ![q,n,a,corrM M n a s]=oneM M:=by
  unfold localT;apply (allT_model M h hi hb _ _ _ _).mpr
  refine ⟨legal_clockM M h hi hb _ _ _ H,?_⟩
  intro i hit
  rw [localRow_modelM M h hi hb,if_pos (cost_min_incM M h hi hb _ _ _ _ _ H hit (hm _ hit))]
  exact one_ne_zero M h

theorem actual_acceptM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier)
    (hm:M.le (scoreM M q n a s) (scoreM M q n a (M.func tightNextCode ![q,n,a,s]))):
    M.func cutVerifierCode ![q,n,a,M.func cappedLiftCode ![q,n,a,s]]=oneM M:=by
  rw [cappedLift_verifier_reductionM M h hi hb]
  by_cases H:LegalCutM M q n a
  · rw [if_pos H];apply localT_from_minM M h hi hb _ _ _ _ H
    intro v hv
    exact le_transM M h hi hb _ _ (tightNext_le_all_flipsM M h hi hb _ _ _ _ (legal_clockM M h hi hb _ _ _ H) _ hv) _ hm
  · rw [if_neg H]

theorem residualLaw_internalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(x:Env M 3):
    Holds M x residualLaw:=by
  apply (residual_sem M x).mpr
  intro s hs hm
  unfold C Ntight at hm
  rw [model_reorder_eq M h,model_reorder_eq M h,model_reorder_eq M h] at hm
  unfold Lcap R
  rw [model_reorder_eq M h,model_reorder_eq M h,value_oneM]
  exact actual_acceptM M h hi hb (x 2) (x 1) (x 0) s hm

theorem closedResidual_internalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    Holds M Fin.elim0 closedResidual:=by
  intro q n a;exact residualLaw_internalM M h hi hb _

theorem cutStatement_from_min_internalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (hm:Holds M Fin.elim0 closedMin):Holds M Fin.elim0 cutStatement:=
  residual_min_implies_cutStatement M h (closedResidual_internalM M h hi hb) hm

#print axioms actual_acceptM
#print axioms closedResidual_internalM
#print axioms cutStatement_from_min_internalM
end
end ATG.GeoCutPVModelResidual1104
