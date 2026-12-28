import GeoCutPVModelCorr1103

/-! The exact formed legality and rank verifier accept the literal
packed sign-correlation witness in arbitrary axiom/induction models. -/
namespace ATG.GeoCutPVModelRank1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVCompare ATG.BinaryPVSelect
open ATG.BinaryPVNamedPower ATG.GeoSISPVForall1097
open ATG.GeoCutPVCorr1099 ATG.GeoCutPVIncident1099 ATG.GeoCutPVVerify1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelRing1102
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelPacked1103
open ATG.GeoCutPVModelPackedBit1103 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelCorr1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def LegalCutM (M:Structure)(q n a:M.Carrier):Prop:=q≠zeroM M ∧ n≠zeroM M ∧
    lenM M a=succM M (mulM M (mulM M n n) (lenM M q))

theorem nzTerm_modelM (M:Structure){k:Nat}(t:Term k)(x:Env M k):value M (nzT t) x=nzM M (value M t x):=by
  change M.func nzCode _=_;congr 1;funext i;fin_cases i;rfl

theorem legalT_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w:M.Carrier):
    value M legalT ![q,n,a,w]=if LegalCutM M q n a then oneM M else zeroM M:=by
  unfold legalT LegalCutM
  rw [value_mulM,value_mulM,nzTerm_modelM,nzTerm_modelM,nz_exactM M h hi,nz_exactM M h hi,
    eqT_correctM M h hi hb,value_lenM,value_succM,value_mulM,value_mulM,value_lenM]
  change mulM M (if q=zeroM M then zeroM M else oneM M)
    (mulM M (if n=zeroM M then zeroM M else oneM M) (if lenM M a=succM M (mulM M (mulM M n n) (lenM M q)) then oneM M else zeroM M))=_
  by_cases hq:q=zeroM M <;> by_cases hn:n=zeroM M <;> by_cases ha:lenM M a=succM M (mulM M (mulM M n n) (lenM M q)) <;>
    simp [hq,hn,ha,zero_mulM M h hi,mul_zeroM M h,mul_oneM M h hi]

theorem legal_square_clockM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a:M.Carrier)
    (H:LegalCutM M q n a):M.le (mulM M n n) (lenM M a):=by
  have hn:lenM M q≠zeroM M:=fun he=>H.1 ((len_zero_iff M h q).mp he)
  have ho: M.le (oneM M) (lenM M q):=(succ_leM M h _ _).mpr ⟨zero_leM M h _,Ne.symm hn⟩
  have hm:=mul_mono_rightM M h hi hb (mulM M n n) ho
  rw [one_mulM M h hi,mul_commM M h hi (lenM M q) _] at hm
  rw [H.2.2];exact right_mono M h hi _ _ hm

theorem legal_clockM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a:M.Carrier)
    (H:LegalCutM M q n a):M.le n (lenM M a):=by
  have ho: M.le (oneM M) n:=(succ_leM M h _ _).mpr ⟨zero_leM M h _,Ne.symm H.2.1⟩
  have hm:=mul_mono_rightM M h hi hb n ho
  rw [one_mulM M h hi] at hm
  exact le_transM M h hi hb _ _ (legal_square_clockM M h hi hb _ _ _ H) _ hm

theorem pairT_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i j:M.Carrier):
    value M pairT (extend j (extend i ![q,n,a,w]))=if cutBitM M n w i j=xorM M (cutBitM M n w (zeroM M) i) (cutBitM M n w (zeroM M) j) then oneM M else zeroM M:=by
  unfold pairT
  rw [eqT_correctM M h hi hb,cutBitT_modelM,modTerm_modelM M h,value_addM,cutBitT_modelM,cutBitT_modelM,value_zM,value_twoM]
  rfl

theorem rankRows_acceptM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i:M.Carrier)
    (hn:M.le n (lenM M a))(hr:∀ j,ltM M j n→cutBitM M n w i j=xorM M (cutBitM M n w (zeroM M) i) (cutBitM M n w (zeroM M) j)):
    value M rankRowsT (extend i ![q,n,a,w])=oneM M:=by
  unfold rankRowsT;apply (allT_model M h hi hb _ _ _ _).mpr
  refine ⟨hn,?_⟩
  intro j hj;rw [pairT_modelM M h hi hb,if_pos (hr j hj)];exact one_ne_zero M h

theorem rankAll_acceptM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w:M.Carrier)
    (hn:M.le n (lenM M a))(hr:RankBitsM M n w):
    value M rankAllT ![q,n,a,w]=oneM M:=by
  unfold rankAllT;apply (allT_model M h hi hb _ _ _ _).mpr
  refine ⟨hn,?_⟩
  intro i hi';rw [rankRows_acceptM M h hi hb _ _ _ _ _ hn (hr.2 i hi')];exact one_ne_zero M h

theorem rankT_acceptM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w:M.Carrier)
    (hn:M.le n (lenM M a))(hr:RankBitsM M n w):value M rankT ![q,n,a,w]=oneM M:=by
  unfold rankT
  rw [value_mulM,leT_correctM M h hi hb,value_lenM,value_mulM,
      rankAll_acceptM M h hi hb _ _ _ _ hn hr]
  change mulM M (if M.le (lenM M w) (mulM M n n) then oneM M else zeroM M) (oneM M)=_
  rw [if_pos hr.1,mul_oneM M h hi]

theorem corr_rank_acceptedM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier)
    (H:LegalCutM M q n a):value M rankT ![q,n,a,corrM M n a s]=oneM M:=
  rankT_acceptM M h hi hb _ _ _ _ (legal_clockM M h hi hb _ _ _ H)
    (corr_rankM M h hi hb _ _ _ (legal_square_clockM M h hi hb _ _ _ H))

#print axioms legalT_modelM
#print axioms corr_rank_acceptedM
end
end ATG.GeoCutPVModelRank1103
