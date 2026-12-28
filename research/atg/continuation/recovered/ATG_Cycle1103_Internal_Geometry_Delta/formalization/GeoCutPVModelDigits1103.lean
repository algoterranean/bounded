import GeoCutPVModelPackedBit1103

/-! Canonical Euclidean digit extraction in every model, and the exact
Boolean sign-correlation XOR arithmetic. -/
namespace ATG.GeoCutPVModelDigits1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelRing1102
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelCompareLoop1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem add_cancelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b c:M.Carrier)
    (he:addM M a c=addM M b c):a=b:=by
  apply le_antisymmM M h hi hb
  · apply (add_order_cancel_rightM M h hi a b c).mp;rw [he];exact le_reflM M h hi _
  · apply (add_order_cancel_rightM M h hi b a c).mp;rw [he];exact le_reflM M h hi _

theorem add_lt_rightM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b:M.Carrier}(c:M.Carrier)
    (hl:ltM M a b):ltM M (addM M a c) (addM M b c):=
  ⟨(add_order_cancel_rightM M h hi a b c).mpr hl.1,fun he=>hl.2 (add_cancelM M h hi hb _ _ _ he)⟩

theorem mul_mono_rightM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b:M.Carrier}(c:M.Carrier)
    (hab:M.le a b):M.le (mulM M a c) (mulM M b c):=by
  have he:=subM_correct M h hi hb b a hab
  rw [←he,mul_commM M h hi (addM M (subM M b a) a) c,mul_addM M h hi,mul_commM M h hi c a]
  exact add_ge_right M h hi _ _

theorem lt_le_transM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b c:M.Carrier}
    (hab:ltM M a b)(hbc:M.le b c):ltM M a c:=by
  refine ⟨le_transM M h hi hb _ _ hbc _ hab.1,?_⟩
  intro he;exact lt_not_reverse M h hi hb hab (he ▸ hbc)

theorem le_lt_transM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b c:M.Carrier}
    (hab:M.le a b)(hbc:ltM M b c):ltM M a c:=by
  refine ⟨le_transM M h hi hb _ _ hbc.1 _ hab,?_⟩
  intro he;exact lt_not_reverse M h hi hb hbc (he ▸ hab)

theorem div_uniqueM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a q d:M.Carrier)(hq:q≠zeroM M)
    (hd:M.le (mulM M d q) a)(hd':¬M.le (mulM M (succM M d) q) a):divM M a q=d:=by
  have hs:=divM_correct M h hi hb a q hq
  let e:=divM M a q
  by_contra hn
  rcases le_totalM M h hi d e with he|he
  · have he':M.le (succM M e) d:=(succ_leM M h _ _).mpr ⟨he,hn⟩
    exact hs.2 (le_transM M h hi hb _ _ hd _ (mul_mono_rightM M h hi hb q he'))
  · have he':M.le (succM M d) e:=(succ_leM M h _ _).mpr ⟨he,Ne.symm hn⟩
    exact hd' (le_transM M h hi hb _ _ hs.1 _ (mul_mono_rightM M h hi hb q he'))

theorem div_mod_decompM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q i j:M.Carrier)
    (hq:q≠zeroM M)(hj:ltM M j q):
    divM M (addM M (mulM M i q) j) q=i∧modM M (addM M (mulM M i q) j) q=j:=by
  let a:=addM M (mulM M i q) j
  have hd:divM M a q=i:=by
    apply div_uniqueM M h hi hb _ _ _ hq (add_ge_left M h hi _ _)
    rw [mul_succ_leftM M h hi]
    change ¬ M.le (addM M (mulM M i q) q) (addM M (mulM M i q) j)
    rw [add_commM M h hi (mulM M i q) q,add_commM M h hi (mulM M i q) j]
    intro he;exact lt_not_reverse M h hi hb hj ((add_order_cancel_rightM M h hi _ _ _).mp he)
  refine ⟨hd,?_⟩
  have he:=(modM_correct M h hi hb a q hq).1
  rw [hd] at he
  apply add_cancelM M h hi hb (modM M a q) j (mulM M i q)
  rw [he];exact add_commM M h hi _ _

theorem row_index_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n i j:M.Carrier)
    (hi':ltM M i n)(hj:ltM M j n):ltM M (addM M (mulM M i n) j) (mulM M n n):=by
  have he:=add_lt_rightM M h hi hb (mulM M i n) hj
  rw [add_commM M h hi j _,add_commM M h hi n _,←mul_succ_leftM M h hi] at he
  exact lt_le_transM M h hi hb he (mul_mono_rightM M h hi hb n ((succ_leM M h _ _).mpr hi'))

theorem two_ne_zeroM (M:Structure)(h:AxModel M):twoM M≠zeroM M:=succ_ne_zero M h _

theorem mod_two_booleanM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a:M.Carrier):
    modM M a (twoM M)=zeroM M∨modM M a (twoM M)=oneM M:=
  le_one_cases M h hi hb _ (lt_succ_implies_leM M h hi hb _ _ (modM_correct M h hi hb a (twoM M) (two_ne_zeroM M h)).2)

def xorM (M:Structure)(a b:M.Carrier):M.Carrier:=modM M (addM M a b) (twoM M)

theorem mod_two_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):modM M (zeroM M) (twoM M)=zeroM M:=by
  have he:ltM M (zeroM M) (twoM M):=⟨zero_leM M h _,Ne.symm (two_ne_zeroM M h)⟩
  have H:=(div_mod_decompM M h hi hb (twoM M) (zeroM M) (zeroM M) (two_ne_zeroM M h) he).2
  rwa [zero_mulM M h hi,add_zeroM M h] at H

theorem mod_two_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):modM M (oneM M) (twoM M)=oneM M:=by
  have he:ltM M (oneM M) (twoM M):=lt_succ_self M h hi _
  have H:=(div_mod_decompM M h hi hb (twoM M) (zeroM M) (oneM M) (two_ne_zeroM M h) he).2
  rwa [zero_mulM M h hi,zero_addM M h hi] at H

theorem mod_two_twoM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):modM M (twoM M) (twoM M)=zeroM M:=by
  have he:ltM M (zeroM M) (twoM M):=⟨zero_leM M h _,Ne.symm (two_ne_zeroM M h)⟩
  have H:=(div_mod_decompM M h hi hb (twoM M) (oneM M) (zeroM M) (two_ne_zeroM M h) he).2
  rwa [one_mulM M h hi,add_zeroM M h] at H

theorem xor_zero_leftM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){b:M.Carrier}
    (H:b=zeroM M∨b=oneM M):xorM M (zeroM M) b=b:=by
  rcases H with rfl|rfl <;> unfold xorM <;> rw [zero_addM M h hi]
  · exact mod_two_zeroM M h hi hb
  · exact mod_two_oneM M h hi hb

theorem xor_one_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):xorM M (oneM M) (oneM M)=zeroM M:=by
  unfold xorM;change modM M (addM M (oneM M) (succM M (zeroM M))) (twoM M)=_
  rw [add_succM M h,add_zeroM M h];exact mod_two_twoM M h hi hb

theorem xor_commM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):xorM M a b=xorM M b a:=by
  unfold xorM;rw [add_commM M h hi]

theorem xor_gaugeM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b c:M.Carrier)
    (ha:a=zeroM M∨a=oneM M)(hc:b=zeroM M∨b=oneM M)(hd:c=zeroM M∨c=oneM M):
    xorM M (xorM M a b) (xorM M a c)=xorM M b c:=by
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    simp only [xor_zero_leftM M h hi hb (Or.inl rfl),xor_zero_leftM M h hi hb (Or.inr rfl),
      xor_commM M h hi (oneM M) (zeroM M),xor_one_oneM M h hi hb]

#print axioms div_mod_decompM
#print axioms row_index_ltM
#print axioms xor_gaugeM
end
end ATG.GeoCutPVModelDigits1103
