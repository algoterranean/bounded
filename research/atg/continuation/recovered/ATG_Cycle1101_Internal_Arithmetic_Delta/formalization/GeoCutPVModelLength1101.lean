import GeoCutPVModelDouble1101

/-! Length and bit endpoint lemmas inside arbitrary models of the named
arithmetic axioms with open and one-block bounded ordinary induction. -/
namespace ATG.GeoCutPVModelLength1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelDouble1101
noncomputable section
set_option maxHeartbeats 3000000

theorem zero_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):∀ a,addM M (zeroM M) a=a:=by
  let p:OpenFormula 1:=.eq (add z (.var 0)) (.var 0)
  apply open_induction M hi p Fin.elim0 (fun a=>addM M (zeroM M) a=a)
  · intro a;change (value M (add z (.var 0)) (extend a Fin.elim0)=a)↔_;rw [value_addM,value_zM];rfl
  · exact add_zeroM M h _
  · intro a ih;rw [add_succM M h,ih]

theorem succ_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,addM M (succM M a) b=succM M (addM M a b):=by
  let p:OpenFormula 2:=.eq (add (succ (.var 1)) (.var 0)) (succ (add (.var 1) (.var 0)))
  apply open_induction M hi p ![a] (fun b=>addM M (succM M a) b=succM M (addM M a b))
  · intro b;change (value M (add (succ (.var 1)) (.var 0)) (extend b ![a])=value M (succ (add (.var 1) (.var 0))) (extend b ![a]))↔_
    rw [value_addM,value_succM,value_succM,value_addM];rfl
  · rw [add_zeroM M h,add_zeroM M h]
  · intro b ih;rw [add_succM M h,add_succM M h,ih]

theorem add_commM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,addM M a b=addM M b a:=by
  let p:OpenFormula 2:=.eq (add (.var 1) (.var 0)) (add (.var 0) (.var 1))
  apply open_induction M hi p ![a] (fun b=>addM M a b=addM M b a)
  · intro b;change (value M (add (.var 1) (.var 0)) (extend b ![a])=value M (add (.var 0) (.var 1)) (extend b ![a]))↔_
    simp only [value_addM];rfl
  · rw [add_zeroM M h,zero_addM M h hi]
  · intro b ih;rw [add_succM M h,succ_addM M h hi,ih]

theorem add_assocM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):∀ c,
    addM M (addM M a b) c=addM M a (addM M b c):=by
  let p:OpenFormula 3:=.eq (add (add (.var 1) (.var 2)) (.var 0)) (add (.var 1) (add (.var 2) (.var 0)))
  apply open_induction M hi p ![a,b] (fun c=>addM M (addM M a b) c=addM M a (addM M b c))
  · intro c;change (value M (add (add (.var 1) (.var 2)) (.var 0)) (extend c ![a,b])=value M (add (.var 1) (add (.var 2) (.var 0))) (extend c ![a,b]))↔_
    simp only [value_addM];rfl
  · rw [add_zeroM M h,add_zeroM M h]
  · intro c ih;rw [add_succM M h,add_succM M h,add_succM M h,ih]

theorem add_order_cancel_rightM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):∀ c,
    M.le (addM M a c) (addM M b c)↔M.le a b:=by
  let p:OpenFormula 3:=iffF (.le (add (.var 1) (.var 0)) (add (.var 2) (.var 0))) (.le (.var 1) (.var 2))
  apply open_induction M hi p ![a,b] (fun c=>M.le (addM M a c) (addM M b c)↔M.le a b)
  · intro c
    change ((M.le (value M (add (.var 1) (.var 0)) (extend c ![a,b])) (value M (add (.var 2) (.var 0)) (extend c ![a,b]))→M.le a b) ∧
      (M.le a b→M.le (value M (add (.var 1) (.var 0)) (extend c ![a,b])) (value M (add (.var 2) (.var 0)) (extend c ![a,b]))))↔_
    simp only [value_addM];exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · rw [add_zeroM M h,add_zeroM M h]
  · intro c ih;rw [add_succM M h,add_succM M h,succ_le_iffM M h hi];exact ih

theorem len_zeroM (M:Structure)(h:AxModel M):lenM M (zeroM M)=zeroM M:=by
  have p:=h _ (.base (.eq (len z) z) (by simp [basic12])) ![zeroM M,zeroM M]
  change value M (len z) _=value M z _ at p
  rw [value_lenM,value_zM] at p
  exact p

theorem len_stepM (M:Structure)(h:AxModel M)(a:M.Carrier)(ha:a≠zeroM M):
    lenM M a=succM M (lenM M (mspM M a (oneM M))):=by
  have p:=h _ (.base (.imp (.not (.eq x z)) (.eq (len x) (succ (len (ms x one))))) (by simp [basic12])) ![a,a]
  change (value M x ![a,a]≠value M z ![a,a])→value M (len x) ![a,a]=value M (succ (len (ms x one))) ![a,a] at p
  simp only [value_lenM,value_zM,value_succM,value_mspM,value_oneM] at p
  exact p ha

theorem len_zero_iff (M:Structure)(h:AxModel M)(a:M.Carrier):lenM M a=zeroM M↔a=zeroM M:=by
  constructor
  · intro he;by_contra ha;rw [len_stepM M h _ ha] at he;exact succ_ne_zero M h _ he
  · rintro rfl;exact len_zeroM M h

theorem half_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    mspM M (zeroM M) (oneM M)=zeroM M:=by
  rcases binary_cases M h (zeroM M) with he|ho
  · apply double_injective M h hi hb;change doubleM M _=doubleM M _;change zeroM M=doubleM M _ at he;rw [←he,double_zero M h]
  · exact (succ_ne_zero M h _ ho.symm).elim

theorem msp_zero_word (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):∀ j,mspM M (zeroM M) j=zeroM M:=by
  let p:OpenFormula 1:=.eq (ms z (.var 0)) z
  apply open_induction M hi p Fin.elim0 (fun j=>mspM M (zeroM M) j=zeroM M)
  · intro j;change (value M (ms z (.var 0)) (extend j Fin.elim0)=value M z (extend j Fin.elim0))↔_
    rw [value_mspM,value_zM];rfl
  · exact msp_zeroM M h _
  · intro j ih;rw [msp_nextM M h hi hb,ih,half_zeroM M h hi hb]

theorem add_pos_right (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier)(hn:b≠zeroM M):
    M.le a (addM M a b)∧a≠addM M a b:=by
  refine ⟨add_ge_left M h hi a b,?_⟩
  rcases predecessorM M h hi hb b with h0|⟨c,_,hc⟩
  · exact (hn h0).elim
  · intro he;rw [←hc,add_succM M h] at he
    apply not_succ_le_self M h (addM M a c)
    rw [←he];exact add_ge_left M h hi _ _

/-- While shifting has not yet reached zero, the current length plus the
shift index equals the original length; this is exact in every model. -/
theorem len_shift_sumM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    ∀ j,mspM M a j≠zeroM M→addM M j (lenM M (mspM M a j))=lenM M a:=by
  let p:OpenFormula 2:=.imp (.not (.eq (ms (.var 1) (.var 0)) z))
    (.eq (add (.var 0) (len (ms (.var 1) (.var 0)))) (len (.var 1)))
  apply open_induction M hi p ![a] (fun j=>mspM M a j≠zeroM M→addM M j (lenM M (mspM M a j))=lenM M a)
  · intro j;change ((value M (ms (.var 1) (.var 0)) (extend j ![a])≠value M z (extend j ![a]))→
      value M (add (.var 0) (len (ms (.var 1) (.var 0)))) (extend j ![a])=value M (len (.var 1)) (extend j ![a]))↔_
    simp only [value_mspM,value_zM,value_addM,value_lenM];rfl
  · intro _;rw [msp_zeroM M h,zero_addM M h hi]
  · intro j ih hj
    have he:=msp_nextM M h hi hb a j
    have hp:mspM M a j≠zeroM M:=by intro hz;apply hj;rw [he,hz,half_zeroM M h hi hb]
    have hl:=len_stepM M h _ hp
    rw [←he] at hl
    have hh:=ih hp
    rw [hl,add_succM M h] at hh
    rw [succ_addM M h hi];exact hh

theorem msp_after_lenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (a j:M.Carrier)(hj:M.le (lenM M a) j):mspM M a j=zeroM M:=by
  by_contra hbad
  have he:=len_shift_sumM M h hi hb a j hbad
  have hn:lenM M (mspM M a j)≠zeroM M:=fun h0=>hbad ((len_zero_iff M h _).mp h0)
  obtain ⟨hle,hne⟩:=add_pos_right M h hi hb j (lenM M (mspM M a j)) hn
  rw [he] at hle hne
  exact hne (le_antisymmM M h hi hb _ _ hle hj)

/-- Actual bit and MSP decomposition. The bit checker is a native formed
symbol and the two cases give exact arithmetic equations in the model. -/
theorem bit_decompositionM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a j:M.Carrier):
    (M.func ATG.BinaryPVGrammarBits.bitCode ![a,j]=zeroM M∧mspM M a j=doubleM M (mspM M a (succM M j)))∨
    (M.func ATG.BinaryPVGrammarBits.bitCode ![a,j]=oneM M∧mspM M a j=succM M (doubleM M (mspM M a (succM M j)))):=by
  rcases msp_parityM M h a j with he|ho
  · left;refine ⟨?_,he⟩;rw [bit_model M h,he];exact lsb_even_allM M h _
  · right;refine ⟨?_,ho⟩;rw [bit_model M h,ho];exact lsb_oddM M h hi _

#print axioms add_order_cancel_rightM
#print axioms len_shift_sumM
#print axioms msp_after_lenM
#print axioms bit_decompositionM
end
end ATG.GeoCutPVModelLength1101
