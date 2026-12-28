import GeoCutPVModelEnergyEntry1104

/-! Internal finite energy identity for the *literal* cost and incident
codes. The induction is a single actual open formula over represented
numeric prefixes of the same formed summation clocks. -/
namespace ATG.GeoCutPVModelEnergy1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVCost1099 ATG.GeoCutPVCorr1099 ATG.GeoCutPVIncident1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102
open ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelRank1103 ATG.GeoCutPVModelEntries1104 ATG.GeoCutPVModelFlip1104 ATG.GeoCutPVModelBest1104
open ATG.GeoCutPVModelProgress1104 ATG.GeoCutPVModelProgressStep1104 ATG.GeoCutPVModelEnergyEntry1104 ATG.GeoCutPVModelCostPrefix1104
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

theorem add_swap_middleM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b c:M.Carrier):
    addM M (addM M a b) c=addM M (addM M a c) b:=by
  rw [add_assocM M h hi,add_assocM M h hi,add_commM M h hi b c]

theorem add_interchangeM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b c d:M.Carrier):
    addM M (addM M a b) (addM M c d)=addM M (addM M a c) (addM M b d):=by
  rw [←add_assocM M h hi (addM M a b) c d,add_swap_middleM M h hi a b c,add_assocM M h hi]

def energyPrefix (M:Structure)(q n a s v k:M.Carrier):Prop:=
  addM M (costPrefM M q n a s k) (incPrefM M q n a (corrM M n a s) v (oneM M) (progressM M n v k))=
  addM M (costPrefM M q n a (flipM M a v s) k) (incPrefM M q n a (corrM M n a s) v (zeroM M) (progressM M n v k))

/-- Variables: [flat index, q, n, a, s, v]. -/
def progTerm : Term 6:=.app progressCode ![.var 0,.var 2,.var 5]
def corrTerm : Term 6:=.app corrCode ![.var 2,.var 3,.var 4]
def flippedTerm : Term 6:=.app flipCode ![.var 3,.var 5,.var 4]
def cpTerm (s:Term 6):Term 6:=.app costPrefCode ![.var 0,.var 1,.var 2,.var 3,s]
def ipTerm (b:Term 6):Term 6:=.app incPrefCode ![progTerm,.var 1,.var 2,.var 3,corrTerm,.var 5,b]
def energyFormula : OpenFormula 6:=.imp (.le (.var 0) (mul (.var 2) (.var 2)))
    (.eq (add (cpTerm (.var 4)) (ipTerm one)) (add (cpTerm flippedTerm) (ipTerm z)))

theorem value_progTermM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v k:M.Carrier):
    value M progTerm (extend k ![q,n,a,s,v])=progressM M n v k:=by
  have he:value M progTerm (extend k ![q,n,a,s,v])=M.func progressCode ![k,n,v]:=by
    change M.func progressCode _=_;congr 1;funext j;fin_cases j <;>rfl
  rw [he,progressCode_modelM M h hi hb]

theorem cpTerm_modelM (M:Structure)(h:AxModel M)(q n a s v k:M.Carrier)(t:Term 6):
    value M (cpTerm t) (extend k ![q,n,a,s,v])=costPrefM M q n a (value M t (extend k ![q,n,a,s,v])) k:=by
  have he:value M (cpTerm t) (extend k ![q,n,a,s,v])=M.func costPrefCode (extend k ![q,n,a,value M t (extend k ![q,n,a,s,v])]):=by
    change M.func costPrefCode _=_;congr 1;funext j;fin_cases j <;>rfl
  rw [he,costPrefCode_modelM M h]

theorem ipTerm_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v k:M.Carrier)(t:Term 6):
    value M (ipTerm t) (extend k ![q,n,a,s,v])=incPrefM M q n a (corrM M n a s) v (value M t (extend k ![q,n,a,s,v])) (progressM M n v k):=by
  have hc:value M corrTerm (extend k ![q,n,a,s,v])=corrM M n a s:=by
    change M.func corrCode _=_;congr 1;funext j;fin_cases j <;>rfl
  have he:value M (ipTerm t) (extend k ![q,n,a,s,v])=M.func incPrefCode (extend (progressM M n v k) ![q,n,a,corrM M n a s,v,value M t (extend k ![q,n,a,s,v])]):=by
    change M.func incPrefCode _=_;congr 1;funext j;fin_cases j <;>first | rfl | exact hc | exact value_progTermM M h hi hb _ _ _ _ _ _
  rw [he,incPrefCode_modelM M h]

theorem energy_formula_semM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v k:M.Carrier):
    Holds M (extend k ![q,n,a,s,v]) (embedOpen energyFormula)↔
      (M.le k (mulM M n n)→energyPrefix M q n a s v k):=by
  change (M.le k (value M (mul (.var 2) (.var 2)) (extend k ![q,n,a,s,v]))→
    value M (add (cpTerm (.var 4)) (ipTerm one)) (extend k ![q,n,a,s,v])=
    value M (add (cpTerm flippedTerm) (ipTerm z)) (extend k ![q,n,a,s,v]))↔_
  have hf:value M flippedTerm (extend k ![q,n,a,s,v])=flipM M a v s:=by
    change M.func flipCode _=_;congr 1;funext j;fin_cases j <;>rfl
  rw [value_mulM,value_addM,value_addM,cpTerm_modelM M h,cpTerm_modelM M h,ipTerm_modelM M h hi hb,ipTerm_modelM M h hi hb,hf,value_oneM,value_zM]
  rfl

theorem energy_prefixM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n):∀ k,M.le k (mulM M n n)→energyPrefix M q n a s v k:=by
  apply open_induction M hi energyFormula ![q,n,a,s,v] (fun k=>M.le k (mulM M n n)→energyPrefix M q n a s v k)
  · exact energy_formula_semM M h hi hb _ _ _ _ _
  · intro _
    unfold energyPrefix
    rw [progress_zeroM M h hi hb _ _ hv,costPref_zeroM M h hi hb,costPref_zeroM M h hi hb,incPref_zeroM M h hi hb,incPref_zeroM M h hi hb]
  · intro k ih hk
    have hkl:ltM M k (mulM M n n):=(succ_leM M h _ _).mp hk
    have hka:=lt_le_transM M h hi hb hkl (legal_square_clockM M h hi hb _ _ _ H)
    have hp:=progress_stepM M h hi hb n v k hv
    have hi':=ih hkl.1
    unfold energyPrefix at hi' ⊢
    rw [costPref_addM M h hi hb _ _ _ _ _ hka hkl,costPref_addM M h hi hb _ _ _ _ _ hka hkl,hp]
    by_cases hh:hitM M v (divM M k n) (modM M k n)
    · have hprog:ltM M (progressM M n v k) n:=progress_hit_boundM M h hi hb _ _ _ _ hv (modM_correct M h hi hb _ _ H.2.1).2 hh
      have hproga:=lt_le_transM M h hi hb hprog (legal_clockM M h hi hb _ _ _ H)
      rw [if_pos hh,incPref_addM M h hi hb _ _ _ _ _ _ _ hproga hprog,incPref_addM M h hi hb _ _ _ _ _ _ _ hproga hprog]
      conv_lhs=>rw [add_interchangeM M h hi]
      conv_rhs=>rw [add_interchangeM M h hi]
      rw [hi',flat_hit_balanceM M h hi hb _ _ _ _ _ _ H hv hh]
    · rw [if_neg hh]
      conv_lhs=>rw [add_swap_middleM M h hi]
      conv_rhs=>rw [add_swap_middleM M h hi]
      rw [hi',flat_nohitM M h hi hb _ _ _ _ _ _ H hkl hh]

theorem exact_energyM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s v:M.Carrier)
    (H:LegalCutM M q n a)(hv:ltM M v n):
    addM M (scoreM M q n a s) (incM M q n a (corrM M n a s) v (oneM M))=
    addM M (scoreM M q n a (flipM M a v s)) (incM M q n a (corrM M n a s) v (zeroM M)):=by
  rw [score_prefixM M h hi hb _ _ _ _ H,score_prefixM M h hi hb _ _ _ _ H,inc_prefixM M h hi hb _ _ _ _ _ _ H,inc_prefixM M h hi hb _ _ _ _ _ _ H]
  have he:=energy_prefixM M h hi hb q n a s v H hv (mulM M n n) (le_reflM M h hi _)
  unfold energyPrefix at he;rw [progress_fullM M h hi hb _ _ hv] at he;exact he

#print axioms energy_prefixM
#print axioms exact_energyM
end
end ATG.GeoCutPVModelEnergy1104
