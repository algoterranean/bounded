import GeoCutPVModelCostPrefix1104

/-! Exact row-major progress of the incident subsequence. A fixed vertex
v sees (j,v) for j<v and (v,j) for j≥v, including the zero diagonal.
All indices and comparisons are the actual represented arithmetic. -/
namespace ATG.GeoCutPVModelProgress1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVSelect ATG.BinaryPVCompare
open ATG.GeoSISPVArithmetic1096
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelRing1102 ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102
open ATG.GeoCutPVModelCorr1103 ATG.GeoCutPVModelCompareStep1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem lt_trichotomyM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):ltM M a b∨a=b∨ltM M b a:=by
  by_cases he:a=b
  · exact Or.inr (Or.inl he)
  · rcases le_totalM M h hi b a with hl|hl
    · exact Or.inl ⟨hl,he⟩
    · exact Or.inr (Or.inr ⟨hl,Ne.symm he⟩)

theorem lt_not_rev_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b:M.Carrier}
    (H:ltM M a b):¬ltM M b a:=fun hh=>lt_not_reverse M h hi hb H hh.1

theorem lt_succ_upperM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b:M.Carrier}
    (H:ltM M a b):ltM M a (succM M b):=lt_le_transM M h hi hb H (lt_succ_self M h hi _).1

theorem div_coord_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(k n:M.Carrier)
    (hn:n≠zeroM M)(hk:ltM M k (mulM M n n)):ltM M (divM M k n) n:=by
  rcases lt_trichotomyM M h hi (divM M k n) n with hl|he|hr
  · exact hl
  · have hs:=(divM_correct M h hi hb k n hn).1;rw [he] at hs
    exact (lt_not_reverse M h hi hb hk hs).elim
  · have hs:=(divM_correct M h hi hb k n hn).1
    exact (lt_not_reverse M h hi hb hk (le_transM M h hi hb _ _ hs _ (mul_mono_rightM M h hi hb n hr.1))).elim

theorem divmod_successorM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(k n:M.Carrier)(hn:n≠zeroM M):
    let r:=divM M k n;let c:=modM M k n
    if succM M c=n then divM M (succM M k) n=succM M r∧modM M (succM M k) n=zeroM M
    else divM M (succM M k) n=r∧modM M (succM M k) n=succM M c:=by
  let r:=divM M k n;let c:=modM M k n
  have H:=modM_correct M h hi hb k n hn
  change addM M c (mulM M r n)=k∧ltM M c n at H
  have hk:addM M (mulM M r n) (succM M c)=succM M k:=by rw [add_commM M h hi, succ_addM M h hi,H.1]
  dsimp only
  by_cases he:succM M c=n
  · rw [if_pos he]
    have H0:ltM M (zeroM M) n:=⟨zero_leM M h _,Ne.symm hn⟩
    have hh:=div_mod_decompM M h hi hb n (succM M r) (zeroM M) hn H0
    have hk2:addM M (mulM M r n) n=succM M k:=(congrArg (fun z=>addM M (mulM M r n) z) he.symm).trans hk
    rw [add_zeroM M h,mul_succ_leftM M h hi,hk2] at hh
    exact hh
  · rw [if_neg he]
    have H1:ltM M (succM M c) n:=⟨(succ_leM M h _ _).mpr H.2,he⟩
    have hh:=div_mod_decompM M h hi hb n r (succM M c) hn H1
    rwa [hk] at hh

def progressCoordM (M:Structure)(n v r c:M.Carrier):M.Carrier:=
  if ltM M r v then if ltM M v c then succM M r else r
  else if r=v then if M.le v c then c else v else n

def hitM (M:Structure)(v r c:M.Carrier):Prop:=
  (ltM M r v ∧ c=v)∨(r=v ∧ M.le v c)

def progressM (M:Structure)(n v k:M.Carrier):M.Carrier:=progressCoordM M n v (divM M k n) (modM M k n)

def progressT : Term 3:=
  let n:=Term.var 1;let v:=Term.var 2
  let r:=divT (.var 0) n;let c:=modT (.var 0) n
  chooseT (leT (succ r) v) (chooseT (leT (succ v) c) (succ r) r)
    (chooseT (eqT r v) (chooseT (leT v c) c v) n)

def progressCode : Code 3:=.compose progressT

theorem progressCode_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v k:M.Carrier):
    M.func progressCode ![k,n,v]=progressM M n v k:=by
  unfold progressCode progressT progressM progressCoordM
  rw [model_compose M h,chooseT_exactM M h hi,chooseT_exactM M h hi,chooseT_exactM M h hi,chooseT_exactM M h hi,
    leT_correctM M h hi hb,leT_correctM M h hi hb,eqT_correctM M h hi hb,leT_correctM M h hi hb,
    value_succM,value_succM,divTerm_modelM M h hi,modTerm_modelM M h]
  change (if (if M.le (succM M (divM M k n)) v then oneM M else zeroM M)=zeroM M then
      (if (if divM M k n=v then oneM M else zeroM M)=zeroM M then n else
       if (if M.le v (modM M k n) then oneM M else zeroM M)=zeroM M then v else modM M k n) else
      (if (if M.le (succM M v) (modM M k n) then oneM M else zeroM M)=zeroM M then divM M k n else succM M (divM M k n)))=_
  have hr:(M.le (succM M (divM M k n)) v)↔ltM M (divM M k n) v:=succ_leM M h _ _
  have hc:(M.le (succM M v) (modM M k n))↔ltM M v (modM M k n):=succ_leM M h _ _
  by_cases h1:ltM M (divM M k n) v <;>by_cases h2:ltM M v (modM M k n) <;>by_cases h3:divM M k n=v <;>by_cases h4:M.le v (modM M k n) <;>
    simp [hr,hc,h1,h2,h3,h4,one_ne_zero M h,not_succ_le_self M h,ltM]

theorem progress_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r c:M.Carrier)
    (hv:ltM M v n)(hc:ltM M c n):M.le (progressCoordM M n v r c) n:=by
  unfold progressCoordM;split
  · rename_i hr;split
    · exact le_transM M h hi hb _ _ hv.1 _ ((succ_leM M h _ _).mpr hr)
    · exact le_transM M h hi hb _ _ hv.1 _ hr.1
  · split
    · split
      · exact hc.1
      · exact hv.1
    · exact le_reflM M h hi _

theorem progress_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v:M.Carrier)(hv:ltM M v n):
    progressM M n v (zeroM M)=zeroM M:=by
  have hn:n≠zeroM M:=fun he=>by rw [he] at hv;exact hv.2 (le_zero_eq M h hi _ hv.1)
  have H:=div_mod_decompM M h hi hb n (zeroM M) (zeroM M) hn ⟨zero_leM M h _,Ne.symm hn⟩
  rw [zero_mulM M h hi,add_zeroM M h] at H
  unfold progressM progressCoordM;rw [H.1,H.2]
  by_cases hz:v=zeroM M
  · subst v;simp [ltM,le_reflM M h hi]
  · have hl:ltM M (zeroM M) v:=⟨zero_leM M h _,Ne.symm hz⟩
    rw [if_pos hl,if_neg (lt_not_rev_ltM M h hi hb hl)]

theorem progress_fullM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v:M.Carrier)(hv:ltM M v n):
    progressM M n v (mulM M n n)=n:=by
  have hn:n≠zeroM M:=fun he=>by rw [he] at hv;exact hv.2 (le_zero_eq M h hi _ hv.1)
  have H:=div_mod_decompM M h hi hb n n (zeroM M) hn ⟨zero_leM M h _,Ne.symm hn⟩
  rw [add_zeroM M h] at H
  unfold progressM progressCoordM;rw [H.1,H.2,if_neg (lt_not_rev_ltM M h hi hb hv),if_neg (Ne.symm hv.2)]

#print axioms divmod_successorM
#print axioms progressCode_modelM
#print axioms progress_fullM
end
end ATG.GeoCutPVModelProgress1104
