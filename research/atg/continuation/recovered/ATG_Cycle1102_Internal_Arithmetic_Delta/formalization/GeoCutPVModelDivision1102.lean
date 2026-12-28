import GeoCutPVModelBisectionLoop1102

/-! Actual subtraction, division and remainder from the repository's
formed bisection programs. In nonstandard models these are characterized
by the arithmetic identities/inequalities, not by an external Nat oracle. -/
namespace ATG.GeoCutPVModelDivision1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVBisectionWitness1071
open ATG.GeoSISPVArithmetic1096
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelCompareClosed1102
open ATG.GeoCutPVModelCompareStep1101
open ATG.GeoCutPVModelRing1102 ATG.GeoCutPVModelBisectionLoop1102 ATG.GeoCutPVModelCompareInvariant1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def subM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func subCode ![a,b]
def divM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func divCode ![a,b]
def modM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func modCode ![a,b]

theorem subTest_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(t a b:M.Carrier):
    M.func subTest (extend t ![a,b])=if M.le (addM M t b) a then oneM M else zeroM M:=by
  unfold subTest;rw [model_compose M h,leT_correctM M h hi hb,value_addM];rfl

theorem subWitness_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)
    (hle:M.le b a):addM M (M.func (witness subTest) (extend (succM M a) ![a,b])) b=a:=by
  let w:=M.func (witness subTest) (extend (succM M a) ![a,b])
  have h0:M.func subTest (extend (zeroM M) ![a,b])≠zeroM M:=by
    rw [subTest_model M h hi hb,zero_addM M h hi,if_pos hle];exact one_ne_zero M h
  have h1:M.func subTest (extend (succM M a) ![a,b])=zeroM M:=by
    rw [subTest_model M h hi hb];apply if_neg;intro hh
    exact not_succ_le_self M h a (le_transM M h hi hb _ _ hh _ (add_ge_left M h hi _ _))
  have hw:=witness_specM M h hi hb subTest (succM M a) ![a,b] h0 h1
  change _∧M.func subTest (extend w ![a,b])≠zeroM M∧M.func subTest (extend (succM M w) ![a,b])=zeroM M at hw
  rw [subTest_model M h hi hb,subTest_model M h hi hb] at hw
  have ht:M.le (addM M w b) a:=by
    by_contra hn;exact hw.2.1 (if_neg hn)
  have ht':¬M.le (addM M (succM M w) b) a:=by
    intro hs;exact one_ne_zero M h ((if_pos hs).symm.trans hw.2.2)
  by_contra he
  apply ht'
  rw [succ_addM M h hi]
  exact (succ_leM M h _ _).mpr ⟨ht,he⟩

theorem subT_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(a b:Term n)(x:Env M n):value M (subT a b) x=if M.le (value M b x) (value M a x) then
      M.func (witness subTest) (extend (succM M (value M a x)) ![value M a x,value M b x]) else zeroM M:=by
  unfold subT
  rw [chooseT_exactM M h hi,leT_correctM M h hi hb,value_zM]
  have he:value M (.app (witness subTest) ![succ a,a,b]) x=
      M.func (witness subTest) (extend (succM M (value M a x)) ![value M a x,value M b x]):=by
    change M.func (witness subTest) _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [he];by_cases hh:M.le (value M b x) (value M a x) <;>simp [hh,one_ne_zero M h]

theorem subM_eval (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):subM M a b=
    if M.le b a then M.func (witness subTest) (extend (succM M a) ![a,b]) else zeroM M:=by
  unfold subM subCode;rw [model_compose M h,subT_model M h hi hb];rfl

theorem subM_correct (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)(hle:M.le b a):
    addM M (subM M a b) b=a:=by
  rw [subM_eval M h hi hb,if_pos hle];exact subWitness_model M h hi hb _ _ hle

theorem subM_underflow (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)(hle:¬M.le b a):subM M a b=zeroM M:=by
  rw [subM_eval M h hi hb,if_neg hle]

theorem divTest_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(t a q:M.Carrier):
    M.func divTest (extend t ![a,q])=if M.le (mulM M t q) a then oneM M else zeroM M:=by
  unfold divTest;rw [model_compose M h,leT_correctM M h hi hb,value_mulM];rfl

theorem divWitness_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q:M.Carrier)
    (hne:q≠zeroM M):let w:=M.func (witness divTest) (extend (succM M a) ![a,q]);
      M.le (mulM M w q) a ∧ ¬M.le (mulM M (succM M w) q) a:=by
  let w:=M.func (witness divTest) (extend (succM M a) ![a,q])
  have h0:M.func divTest (extend (zeroM M) ![a,q])≠zeroM M:=by
    rw [divTest_model M h hi hb,zero_mulM M h hi,if_pos (zero_leM M h _)];exact one_ne_zero M h
  have h1:M.func divTest (extend (succM M a) ![a,q])=zeroM M:=by
    rw [divTest_model M h hi hb];apply if_neg;intro hh
    rcases predecessorM M h hi hb q with hz|⟨c,_,hc⟩
    · exact hne hz
    · rw [←hc,mul_succM M h] at hh
      exact not_succ_le_self M h a (le_transM M h hi hb _ _ hh _ (add_ge_right M h hi _ _))
  have hw:=witness_specM M h hi hb divTest (succM M a) ![a,q] h0 h1
  change _∧M.func divTest (extend w ![a,q])≠zeroM M∧M.func divTest (extend (succM M w) ![a,q])=zeroM M at hw
  rw [divTest_model M h hi hb,divTest_model M h hi hb] at hw
  constructor
  · by_contra hn;exact hw.2.1 (if_neg hn)
  · intro hs;exact one_ne_zero M h ((if_pos hs).symm.trans hw.2.2)

theorem divT_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)
    {n:Nat}(a q:Term n)(x:Env M n):value M (divT a q) x=if value M q x=zeroM M then zeroM M else
      M.func (witness divTest) (extend (succM M (value M a x)) ![value M a x,value M q x]):=by
  unfold divT
  rw [chooseT_exactM M h hi,value_zM]
  have he:value M (.app (witness divTest) ![succ a,a,q]) x=
      M.func (witness divTest) (extend (succM M (value M a x)) ![value M a x,value M q x]):=by
    change M.func (witness divTest) _=_;congr 1;funext i;fin_cases i <;>rfl
  rw [he]

theorem divM_eval (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a q:M.Carrier):divM M a q=
    if q=zeroM M then zeroM M else M.func (witness divTest) (extend (succM M a) ![a,q]):=by
  unfold divM divCode;rw [model_compose M h,divT_model M h hi];rfl

theorem divM_correct (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q:M.Carrier)(hne:q≠zeroM M):
    M.le (mulM M (divM M a q) q) a∧¬M.le (mulM M (succM M (divM M a q)) q) a:=by
  rw [divM_eval M h hi,if_neg hne];exact divWitness_model M h hi hb _ _ hne

theorem modT_model (M:Structure){n:Nat}(a q:Term n)(x:Env M n):value M (modT a q) x=
    subM M (value M a x) (mulM M (value M q x) (divM M (value M a x) (value M q x))):=by
  unfold modT subM divM
  change M.func subCode _=M.func subCode _
  congr 1;funext j;fin_cases j
  · rfl
  · change value M (mul q (.app divCode ![a,q])) x=_
    rw [value_mulM]
    congr 1
    change M.func divCode _=M.func divCode _
    congr 1;funext i;fin_cases i <;>rfl

theorem modM_eval (M:Structure)(h:AxModel M)(a q:M.Carrier):modM M a q=subM M a (mulM M q (divM M a q)):=by
  unfold modM modCode;rw [model_compose M h,modT_model];rfl

theorem modM_correct (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q:M.Carrier)(hne:q≠zeroM M):
    addM M (modM M a q) (mulM M (divM M a q) q)=a∧ltM M (modM M a q) q:=by
  obtain ⟨hle,hnot⟩:=divM_correct M h hi hb a q hne
  have hsum:addM M (modM M a q) (mulM M (divM M a q) q)=a:=by
    rw [modM_eval M h,mul_commM M h hi q (divM M a q)]
    exact subM_correct M h hi hb _ _ hle
  refine ⟨hsum,?_⟩
  have hn:¬M.le q (modM M a q):=by
    intro hq
    have hh:M.le (mulM M (succM M (divM M a q)) q) (addM M (modM M a q) (mulM M (divM M a q) q)):=by
      rw [mul_succ_leftM M h hi,add_commM M h hi (mulM M (divM M a q) q) q]
      exact (add_order_cancel_rightM M h hi _ _ _).mpr hq
    rw [hsum] at hh
    exact hnot hh
  refine ⟨(le_totalM M h hi q (modM M a q)).resolve_right hn,?_⟩
  intro he;apply hn;rw [he];exact le_reflM M h hi _

/-- Actual fixed-width row-major cell access is a represented modulus of
an actual MSP shift, and its digit is below the represented block base. -/
theorem cellTerm_model (M:Structure){n:Nat}(q cols a r i:Term n)(x:Env M n):
    value M (cellTerm q cols a r i) x=
    subM M (mspM M (value M a x) (mulM M (lenM M (value M q x)) (addM M (mulM M (value M r x) (value M cols x)) (value M i x))))
      (mulM M (shM M (value M q x) (oneM M))
        (divM M (mspM M (value M a x) (mulM M (lenM M (value M q x)) (addM M (mulM M (value M r x) (value M cols x)) (value M i x)))) (shM M (value M q x) (oneM M)))):=by
  unfold cellTerm;rw [modT_model];simp only [value_mspM,value_mulM,value_addM,value_lenM,value_shM,value_oneM]

#print axioms subM_correct
#print axioms divM_correct
#print axioms modM_correct
#print axioms cellTerm_model
end
end ATG.GeoCutPVModelDivision1102
