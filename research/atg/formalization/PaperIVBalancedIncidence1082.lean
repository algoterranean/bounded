import PaperIVBalancedInput1082
import PaperIVBalancedSparse1081

/-! Exact occurrence relation of the emitted coefficient word inside bare
V0. Each old row preserves its distinct coordinate incidence through the
copy map; each equality row touches precisely its two endpoints. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

theorem source_occ_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp k i : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (hk : strict M k m) (hi : M.le i rp) :
    OccM M rp k i O ↔ ∃ a,M.le a r ∧ i=rectPosM M r (suc M k) a ∧ OccM M r k a I := by
  let F:=basic_facts M HV s
  have hkb:=source_row_bound M HV s r m k hk
  constructor
  · rintro ⟨t,ht,j,hj,h|h⟩
    · rcases (coefficient_target_iff M HV s r m rp k t i j I O hD hO hkb ht hi hj).mp h with h|h
      · obtain ⟨_,a,ha,b,hb,hI,hai,hbj⟩:=h
        exact ⟨a,ha,hai,t,ht,b,hb,Or.inl hI⟩
      · exact False.elim (linkAt_not_source M HV s r m k t i j hk h)
    · rcases (coefficient_target_iff M HV s r m rp k t j i I O hD hO hkb ht hj hi).mp h with h|h
      · obtain ⟨_,a,ha,b,hb,hI,haj,hbi⟩:=h
        exact ⟨b,hb,hbi,t,ht,a,ha,Or.inr hI⟩
      · exact False.elim (linkAt_not_source M HV s r m k t j i hk h)
  · rintro ⟨a,ha,rfl,t,ht,b,hb,h|h⟩
    all_goals
      have hbj:=copy_coordinate_bound M HV s r m (suc M k) b (suc_le_of_strict F _ _ hk) hb
      rw [←hD] at hbj
      have hj := (F.B11 _ _).mpr hbj
    · exact ⟨t,ht,_,hj,Or.inl ((coefficient_target_iff M HV s r m rp k t _ _ I O hD hO hkb ht hi hj).mpr
        (Or.inl ⟨hk,a,ha,b,hb,h,rfl,rfl⟩))⟩
    · exact ⟨t,ht,_,hj,Or.inr ((coefficient_target_iff M HV s r m rp k t _ _ I O hD hO hkb ht hj hi).mpr
        (Or.inl ⟨hk,b,hb,a,ha,h,rfl,rfl⟩))⟩

theorem link_occ_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp a b i : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (ha : strict M a m) (hb : M.le b r) (hi : M.le i rp) :
    OccM M rp (M.add m (rectPosM M r a b)) i O ↔
      i=rectPosM M r a b ∨ i=rectPosM M r (suc M a) b := by
  let F:=basic_facts M HV s
  let k:=M.add m (rectPosM M r a b)
  have hk:=link_row_bound M HV s r m a b ha hb
  constructor
  · rintro ⟨t,ht,j,hj,h|h⟩
    · rcases (coefficient_target_iff M HV s r m rp k t i j I O hD hO hk ht hi hj).mp h with h|h
      · exact False.elim (equality_row_not_source M HV s r m a b h.1)
      · obtain ⟨a',ha',b',hb',he,h⟩:=h
        obtain ⟨he1,he2⟩:=link_row_injective M HV s r m a a' b b' hb hb' he
        subst a'; subst b'
        exact h.elim (fun h=>Or.inl h.2.1) (fun h=>Or.inr h.2.1)
    · rcases (coefficient_target_iff M HV s r m rp k t j i I O hD hO hk ht hj hi).mp h with h|h
      · exact False.elim (equality_row_not_source M HV s r m a b h.1)
      · obtain ⟨a',ha',b',hb',he,h⟩:=h
        obtain ⟨he1,he2⟩:=link_row_injective M HV s r m a a' b b' hb hb' he
        subst a'; subst b'
        exact h.elim (fun h=>Or.inl (h.2.2.trans h.2.1)) (fun h=>Or.inr (h.2.2.trans h.2.1))
  · rintro (he|he)
    · subst i
      exact ⟨M.zero,F.B9 _,_,hi,Or.inl
        ((coefficient_target_iff M HV s r m rp k M.zero _ _ I O hD hO hk (F.B9 _) hi hi).mpr
          (Or.inr ⟨a,ha,b,hb,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩))⟩
    · subst i
      exact ⟨M.one,slot_one_le_two M HV s,_,hi,Or.inl
        ((coefficient_target_iff M HV s r m rp k M.one _ _ I O hD hO hk (slot_one_le_two M HV s) hi hi).mpr
          (Or.inr ⟨a,ha,b,hb,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩))⟩

theorem four_cannot_use_three {α : Type*} (a b c d x y z : α) (h : DistinctFour a b c d)
    (ha : a=x ∨ a=y ∨ a=z) (hb : b=x ∨ b=y ∨ b=z)
    (hc : c=x ∨ c=y ∨ c=z) (hd : d=x ∨ d=y ∨ d=z) : False := by
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    rcases hc with hc|hc|hc <;> rcases hd with hd|hd|hd <;> simp_all [DistinctFour]

/-- A target coordinate's possible equation rows are: its own old source
row (if not a root), its outgoing equality link, its incoming link.
No counting or row-selection function is assumed in the argument. -/
theorem touch_rows_cases (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp a b k : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (ha : M.le a m) (hb : M.le b r)
    (hk : strict M k (outRowsM M r m))
    (h : OccM M rp k (rectPosM M r a b) O) :
    (∃ p,a=suc M p ∧ k=p) ∨ k=M.add m (rectPosM M r a b) ∨
      (∃ p,a=suc M p ∧ k=M.add m (rectPosM M r p b)) := by
  let F:=basic_facts M HV s
  have hi:=copy_coordinate_bound M HV s r m a b ha hb
  rw [←hD] at hi
  have hi':= (F.B11 _ _).mpr hi
  rcases emitted_row_coverage M HV s r m k hk with hk'|⟨c,hc,d,hd,he⟩
  · obtain ⟨j,hj,he,_⟩:=(source_occ_iff M HV s r m rp k _ I O hD hO hk' hi').mp h
    obtain ⟨ha',hb'⟩:=rect_unique_general F HV s a (suc M k) b j (suc M r)
      ((F.B11 _ _).mp hb) ((F.B11 _ _).mp hj) he
    exact Or.inl ⟨k,ha',rfl⟩
  · rw [he] at h
    rcases (link_occ_iff M HV s r m rp c d _ I O hD hO hc hd hi').mp h with h|h
    · obtain ⟨ha',hb'⟩:=rect_unique_general F HV s a c b d (suc M r)
        ((F.B11 _ _).mp hb) ((F.B11 _ _).mp hd) h
      exact Or.inr (Or.inl (by rw [he,ha',hb']))
    · obtain ⟨ha',hb'⟩:=rect_unique_general F HV s a (suc M c) b d (suc M r)
        ((F.B11 _ _).mp hb) ((F.B11 _ _).mp hd) h
      exact Or.inr (Or.inr ⟨c,ha',by rw [he,hb']⟩)

end ATG.PaperIVBalanced1082
