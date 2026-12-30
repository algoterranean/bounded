import GeoCutPVModelOrder1101

/-! Binary halving uniqueness in arbitrary models. All order and double
laws are derived from the literal base recurrences and indicated ordinary
induction schemes; no actual natural-number representation is assumed. -/
namespace ATG.GeoCutPVModelDouble1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
noncomputable section
set_option maxHeartbeats 3000000

def doubleM (M:Structure)(a:M.Carrier):M.Carrier:=mulM M (twoM M) a

theorem add_twoM (M:Structure)(h:AxModel M)(a:M.Carrier):addM M a (twoM M)=succM M (succM M a):=by
  unfold twoM oneM
  rw [add_succM M h,add_succM M h,add_zeroM M h]

theorem double_zero (M:Structure)(h:AxModel M):doubleM M (zeroM M)=zeroM M:=mul_zeroM M h _

theorem double_succ (M:Structure)(h:AxModel M)(a:M.Carrier):doubleM M (succM M a)=succM M (succM M (doubleM M a)):=by
  unfold doubleM;rw [mul_succM M h,add_twoM M h]

theorem double_mono (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    ∀ b,M.le a b→M.le (doubleM M a) (doubleM M b):=by
  let p:OpenFormula 2:=.imp (.le (.var 1) (.var 0)) (.le (mul two (.var 1)) (mul two (.var 0)))
  apply open_induction M hi p ![a] (fun b=>M.le a b→M.le (doubleM M a) (doubleM M b))
  · intro b;change (M.le a b→M.le (value M (mul two (.var 1)) (extend b ![a])) (value M (mul two (.var 0)) (extend b ![a])))↔_
    simp only [value_mulM,value_twoM];rfl
  · intro ha
    have he:=le_zero_eq M h hi _ ha;rw [he];exact le_reflM M h hi _
  · intro b ih hab
    by_cases h0:M.le a b
    · rw [double_succ M h]
      exact right_mono M h hi _ _ (right_mono M h hi _ _ (ih h0))
    · have hba:M.le b a:=(le_totalM M h hi b a).resolve_left h0
      have hne:b≠a:=fun he=>h0 (he ▸ le_reflM M h hi a)
      have he:=le_antisymmM M h hi hb _ _ hab ((succ_leM M h _ _).mpr ⟨hba,hne⟩)
      rw [he];exact le_reflM M h hi _

/-- If a<b, then not even the next odd value at a can equal twice b. -/
theorem double_strict (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {a b:M.Carrier}(hab:M.le a b)(hne:a≠b):
    M.le (succM M (succM M (doubleM M a))) (doubleM M b):=by
  rw [←double_succ M h]
  exact double_mono M h hi hb _ _ ((succ_leM M h _ _).mpr ⟨hab,hne⟩)

theorem double_injective (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    Function.Injective (doubleM M):=by
  intro a b he;by_contra hn
  rcases le_totalM M h hi b a with h1|h1
  · have hh:=double_strict M h hi hb h1 hn
    rw [he] at hh
    have hh':= (succ_leM M h _ _).mp hh
    exact not_succ_le_self M h _ hh'.1
  · have hh:=double_strict M h hi hb h1 (Ne.symm hn)
    rw [←he] at hh
    have hh':= (succ_leM M h _ _).mp hh
    exact not_succ_le_self M h _ hh'.1

theorem double_ne_odd (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    doubleM M a≠succM M (doubleM M b):=by
  intro he
  rcases le_totalM M h hi b a with hab|hba
  · have he2:=double_mono M h hi hb _ _ hab
    rw [he] at he2;exact not_succ_le_self M h _ he2
  · by_cases hab:a=b
    · subst b;have hh:=le_reflM M h hi (doubleM M a)
      apply not_succ_le_self M h (doubleM M a); rw [←he]; exact hh
    · have hh:=double_strict M h hi hb hba (Ne.symm hab)
      rw [he] at hh;exact not_succ_le_self M h _ hh

theorem binary_unique (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (v p q:M.Carrier)(hp:v=doubleM M p∨v=succM M (doubleM M p))
    (hq:v=doubleM M q∨v=succM M (doubleM M q)):p=q:=by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact double_injective M h hi hb (hp.symm.trans hq)
  · exact (double_ne_odd M h hi hb _ _ (hp.symm.trans hq)).elim
  · exact (double_ne_odd M h hi hb _ _ (hq.symm.trans hp)).elim
  · exact double_injective M h hi hb (succ_injectiveM M h hi (hp.symm.trans hq))

/-- Iterated MSP shift is exactly one more literal half. This is the
arbitrary-model replacement for the standard `msp_next` numeric lemma. -/
theorem msp_nextM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a j:M.Carrier):
    mspM M a (succM M j)=mspM M (mspM M a j) (oneM M):=by
  apply binary_unique M h hi hb (mspM M a j)
  · exact msp_parityM M h a j
  · exact binary_cases M h (mspM M a j)

#print axioms double_injective
#print axioms double_ne_odd
#print axioms msp_nextM
end
end ATG.GeoCutPVModelDouble1101
