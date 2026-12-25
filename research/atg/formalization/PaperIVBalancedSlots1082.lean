import PaperIVBalancedCoverage1082

/-! Exact literal target row slots of the emitted rectangular source:
old rows read only the corresponding copied source monomial, equality
rows read exactly the two specified squares. The proof works on arbitrary
bare V0 model data, including nonstandard dimensions. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

theorem source_row_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k : M.Num) (hk : strict M k m) : strict M k (outRowsM M r m) :=
  strict_le_trans (basic_facts M HV s) HV s _ _ _ hk ((basic_facts M HV s).B8 m (M.mul m (suc M r)))

theorem linkAt_not_source (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (hk : strict M k m) : ¬LinkAt M r m k t i j := by
  let F:=basic_facts M HV s
  rintro ⟨a,ha,b,hb,he,_⟩
  have hge : M.le m k:=by rw [he]; exact F.B8 _ _
  exact hk.2 (F.B7 _ _ hk.1 hge)

theorem equality_row_not_source (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m a b : M.Num) : ¬strict M (M.add m (rectPosM M r a b)) m := by
  let F:=basic_facts M HV s
  intro h
  exact h.2 (F.B7 _ _ h.1 (F.B8 _ _))

theorem coefficient_target_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp k t i j : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (hk : strict M k (outRowsM M r m))
    (ht : M.le t (nv M 2)) (hi : M.le i rp) (hj : M.le j rp) :
    M.bit (coeffM M rp k t i j) O ↔ OldAt M r m k t i j I ∨ LinkAt M r m k t i j := by
  change M.bit (outAddressM M (suc M rp) k t i j) O ↔ _
  rw [hD]
  have hi' := ((basic_facts M HV s).B11 i rp).mp hi
  have hj' := ((basic_facts M HV s).B11 j rp).mp hj
  rw [hD] at hi' hj'
  exact emitted_at M HV s r m k t i j I O hO hk ht hi' hj'

theorem source_slot_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp k t : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (hk : strict M k m) (ht : M.le t (nv M 2)) :
    SlotTruth M false rp k t O W ↔ RectSlotTruth M r k t I W := by
  let F:=basic_facts M HV s
  have hk' := source_row_bound M HV s r m k hk
  constructor
  · rintro ⟨i,hi,j,hj,hc,h1,h2⟩
    rcases (coefficient_target_iff M HV s r m rp k t i j I O hD hO hk' ht hi hj).mp hc with h|h
    · obtain ⟨_,a,ha,b,hb,hI,he1,he2⟩:=h
      exact ⟨a,ha,b,hb,hI,he1 ▸ h1,he2 ▸ h2⟩
    · exact False.elim (linkAt_not_source M HV s r m k t i j hk h)
  · rintro ⟨a,ha,b,hb,hI,h1,h2⟩
    let i:=rectPosM M r (suc M k) a
    let j:=rectPosM M r (suc M k) b
    have hi:=copy_coordinate_bound M HV s r m (suc M k) a (suc_le_of_strict F _ _ hk) ha
    have hj:=copy_coordinate_bound M HV s r m (suc M k) b (suc_le_of_strict F _ _ hk) hb
    rw [←hD] at hi hj
    have hi' := (F.B11 _ _).mpr hi
    have hj' := (F.B11 _ _).mpr hj
    exact ⟨i,hi',j,hj',(coefficient_target_iff M HV s r m rp k t i j I O hD hO hk' ht hi' hj').mpr
      (Or.inl ⟨hk,a,ha,b,hb,hI,rfl,rfl⟩),h1,h2⟩

theorem link_row_injective (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m a a' b b' : M.Num) (hb : M.le b r) (hb' : M.le b' r)
    (he : M.add m (rectPosM M r a b)=M.add m (rectPosM M r a' b')) : a=a' ∧ b=b' := by
  let F:=basic_facts M HV s
  exact rect_unique_general F HV s a a' b b' (suc M r) ((F.B11 _ _).mp hb) ((F.B11 _ _).mp hb')
    (add_cancel_left F HV s _ _ _ he)

theorem link_slot_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp a b t : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (ha : strict M a m) (hb : M.le b r)
    (ht : M.le t (nv M 2)) :
    SlotTruth M false rp (M.add m (rectPosM M r a b)) t O W ↔
      (t=M.zero ∧ M.bit (rectPosM M r a b) W) ∨
      (t=M.one ∧ M.bit (rectPosM M r (suc M a) b) W) := by
  let F:=basic_facts M HV s
  let k:=M.add m (rectPosM M r a b)
  have hk:=link_row_bound M HV s r m a b ha hb
  constructor
  · rintro ⟨i,hi,j,hj,hc,h1,h2⟩
    rcases (coefficient_target_iff M HV s r m rp k t i j I O hD hO hk ht hi hj).mp hc with h|h
    · exact False.elim (equality_row_not_source M HV s r m a b h.1)
    · obtain ⟨a',ha',b',hb',he,h⟩:=h
      obtain ⟨he1,he2⟩:=link_row_injective M HV s r m a a' b b' hb hb' he
      subst a'; subst b'
      rcases h with ⟨ht',hi',hj'⟩|⟨ht',hi',hj'⟩
      · exact Or.inl ⟨ht',hi' ▸ h1⟩
      · exact Or.inr ⟨ht',hi' ▸ h1⟩
  · rintro (⟨ht',h⟩|⟨ht',h⟩)
    · let i:=rectPosM M r a b
      have hi:=copy_coordinate_bound M HV s r m a b ha.1 hb
      rw [←hD] at hi
      have hi' := (F.B11 _ _).mpr hi
      exact ⟨i,hi',i,hi',(coefficient_target_iff M HV s r m rp k t i i I O hD hO hk ht hi' hi').mpr
        (Or.inr ⟨a,ha,b,hb,rfl,Or.inl ⟨ht',rfl,rfl⟩⟩),h,h⟩
    · let i:=rectPosM M r (suc M a) b
      have hi:=copy_coordinate_bound M HV s r m (suc M a) b (suc_le_of_strict F _ _ ha) hb
      rw [←hD] at hi
      have hi' := (F.B11 _ _).mpr hi
      exact ⟨i,hi',i,hi',(coefficient_target_iff M HV s r m rp k t i i I O hD hO hk ht hi' hi').mpr
        (Or.inr ⟨a,ha,b,hb,rfl,Or.inr ⟨ht',rfl,rfl⟩⟩),h,h⟩

end ATG.PaperIVBalanced1082
