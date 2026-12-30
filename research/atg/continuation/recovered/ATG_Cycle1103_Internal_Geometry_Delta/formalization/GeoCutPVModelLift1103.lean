import GeoCutPVModelRank1103

/-! Exact model semantics of the capped native lift. For a legal instance
the full verifier reduces to the actual local checker; invalid instances
are discharged internally with the zero witness. -/
namespace ATG.GeoCutPVModelLift1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVCompare ATG.BinaryPVSelect
open ATG.GeoCutPVVerify1099 ATG.GeoCutPVCorr1099 ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVInternalCaps1100
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelRing1102
open ATG.GeoCutPVModelRecursion1101 ATG.GeoCutPVModelPackShift1103 ATG.GeoCutPVModelPowerShift1102
open ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelRank1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem liftCode_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier):
    M.func liftCode ![q,n,a,s]=if LegalCutM M q n a then corrM M n a s else zeroM M:=by
  unfold liftCode;rw [model_compose M h,chooseT_exactM M h hi,legalT_modelM M h hi hb,value_zM]
  have he:value M (.app corrCode ![.var 1,.var 2,.var 3]) ![q,n,a,s]=corrM M n a s:=by
    change M.func corrCode _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [he]
  by_cases H:LegalCutM M q n a <;> simp [H,one_ne_zero M h]

theorem liftCode_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier):
    M.le (M.func liftCode ![q,n,a,s]) (powM M a):=by
  rw [liftCode_modelM M h hi hb];split
  · rename_i H
    have hs:=corr_sizeM M h hi hb n a s
    have hc:=legal_square_clockM M h hi hb q n a H
    exact (shift_end_lt_powM M h hi hb _ _ (msp_after_lenM M h hi hb _ _ (le_transM M h hi hb _ _ hc _ hs))).1
  · exact zero_leM M h _

theorem cappedLift_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier):
    M.func cappedLiftCode ![q,n,a,s]=M.func liftCode ![q,n,a,s]:=by
  unfold cappedLiftCode
  rw [model_compose M h]
  have he:value M (.app cappedLiftLoop ![z,.var 0,.var 1,.var 2,.var 3]) ![q,n,a,s]=
    M.func cappedLiftLoop (extend (zeroM M) ![q,n,a,s]):=by
    change M.func cappedLiftLoop _=_;congr 1;funext i;fin_cases i <;> first | rfl | exact value_zM M _
  rw [he];unfold cappedLiftLoop
  apply notation_zeroM M h
  rw [model_compose M h,value_shM,value_oneM]
  exact liftCode_boundM M h hi hb q n a s

theorem cappedLift_verifier_reductionM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier):
    M.func cutVerifierCode ![q,n,a,M.func cappedLiftCode ![q,n,a,s]]=
      if LegalCutM M q n a then value M localT ![q,n,a,corrM M n a s] else oneM M:=by
  rw [cappedLift_modelM M h hi hb,liftCode_modelM M h hi hb]
  by_cases H:LegalCutM M q n a
  · rw [if_pos H,if_pos H]
    unfold cutVerifierCode
    rw [model_compose M h,chooseT_exactM M h hi,legalT_modelM M h hi hb,if_pos H,if_neg (one_ne_zero M h),value_mulM,
      corr_rank_acceptedM M h hi hb _ _ _ _ H,one_mulM M h hi]
  · rw [if_neg H,if_neg H]
    unfold cutVerifierCode
    rw [model_compose M h,chooseT_exactM M h hi,legalT_modelM M h hi hb,if_neg H,if_pos rfl,eqT_correctM M h hi hb,value_zM]
    change (if zeroM M=zeroM M then oneM M else zeroM M)=_
    rw [if_pos rfl]

#print axioms cappedLift_modelM
#print axioms cappedLift_verifier_reductionM
end
end ATG.GeoCutPVModelLift1103
