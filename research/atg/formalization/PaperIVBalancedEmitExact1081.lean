import PaperIVBalancedEmit1081

/-! Exact semantic interpretation of every legal output coefficient
address in the bounded-model emitted word. No spurious monomial can
be produced by an address collision, including marker separation
and the disjoint old-row and equality-row regions. -/
namespace ATG.PaperIVBalanced1081
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079

def OldAt (M : Model) (r m k t i j : M.Num) (I : M.Str) : Prop :=
  strict M k m ∧ ∃ a,M.le a r ∧ ∃ b,M.le b r ∧ M.bit (coeffM M r k t a b) I ∧
    i=rectPosM M r (suc M k) a ∧ j=rectPosM M r (suc M k) b

def LinkAt (M : Model) (r m k t i j : M.Num) : Prop :=
  ∃ a,strict M a m ∧ ∃ b,M.le b r ∧
    k=M.add m (rectPosM M r a b) ∧
      ((t=M.zero ∧ i=rectPosM M r a b ∧ j=i) ∨
       (t=M.one ∧ i=rectPosM M r (suc M a) b ∧ j=i))

theorem copy_coordinate_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k i : M.Num) (hk : M.le k m) (hi : M.le i r) :
    strict M (rectPosM M r k i) (rectAreaM M r m) :=
  rect_inside_general (basic_facts M HV s) HV s k m i _ hk
    (((basic_facts M HV s).B11 i r).mp hi)

theorem link_row_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k i : M.Num) (hk : strict M k m) (hi : M.le i r) :
    strict M (M.add m (rectPosM M r k i)) (outRowsM M r m) := by
  let F:=basic_facts M HV s
  have hb:=rect_inside_general F HV s k k i (suc M r) (le_refl F _) ((F.B11 _ _).mp hi)
  have hc:=strict_le_trans F HV s _ _ _ hb (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))
  exact add_strict_left F HV s _ _ _ hc

theorem emitted_at (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (I O : M.Str)
    (hO : EmittedWord M r m I O) (hk : strict M k (outRowsM M r m))
    (ht : M.le t (nv M 2)) (hi : strict M i (rectAreaM M r m)) (hj : strict M j (rectAreaM M r m)) :
    M.bit (outAddressM M (rectAreaM M r m) k t i j) O ↔
      OldAt M r m k t i j I ∨ LinkAt M r m k t i j := by
  let F:=basic_facts M HV s
  let A:=outAreaM M r m
  let D:=rectAreaM M r m
  let u:=outAddressM M D k t i j
  have hu : strict M u A:=outAddress_bound M HV s r m k t i j hk ht hi hj
  have hbit:=hO.2.2 u (strict_le_trans F HV s _ _ _ hu (le_suc F _ _ (le_refl F _)))
  rw [hbit]
  constructor
  · rintro (hbad|hold|hlink)
    · exact False.elim (hu.2 hbad)
    · obtain ⟨a,ha,hsa,b,hb,c,hc,d,hd,hI,he⟩:=hold
      have hci:=copy_coordinate_bound M HV s r m (suc M a) c (suc_le_of_strict F _ _ hsa) hc
      have hcj:=copy_coordinate_bound M HV s r m (suc M a) d (suc_le_of_strict F _ _ hsa) hd
      obtain ⟨hka,htb,hic,hjd⟩:=outAddress_injective M HV s D k a t b i _ j _ ht hb hi hci hj hcj he
      left
      subst a
      subst b
      exact ⟨hsa,c,hc,d,hd,hI,hic,hjd⟩
    · obtain ⟨a,ha,hsa,b,hb,he⟩:=hlink
      have hprev:=copy_coordinate_bound M HV s r m a b ha hb
      have hnext:=copy_coordinate_bound M HV s r m (suc M a) b (suc_le_of_strict F _ _ hsa) hb
      right
      rcases he with he|he
      · obtain ⟨hk',ht',hi',hj'⟩:=outAddress_injective M HV s D k (M.add m (rectPosM M r a b))
          t M.zero i _ j _ ht (F.B9 _) hi hprev hj hprev he
        exact ⟨a,hsa,b,hb,hk',Or.inl ⟨ht',hi',hj'.trans hi'.symm⟩⟩
      · obtain ⟨hk',ht',hi',hj'⟩:=outAddress_injective M HV s D k (M.add m (rectPosM M r a b))
          t M.one i _ j _ ht (by have h:=nv_le F 1 2 (by decide); change M.le (M.add M.zero M.one) (nv M 2) at h; rwa [zero_add F HV s] at h) hi hnext hj hnext he
        exact ⟨a,hsa,b,hb,hk',Or.inr ⟨ht',hi',hj'.trans hi'.symm⟩⟩
  · rintro (hold|hlink)
    · obtain ⟨hk',a,ha,b,hb,hI,hi',hj'⟩:=hold
      exact Or.inr (Or.inl ⟨k,hk'.1,hk',t,ht,a,ha,b,hb,hI,by rw [show u=outAddressM M D k t i j from rfl,hi',hj']⟩)
    · obtain ⟨a,ha,b,hb,hk',he⟩:=hlink
      apply Or.inr
      apply Or.inr
      refine ⟨a,ha.1,ha,b,hb,?_⟩
      rcases he with ⟨ht',hi',hj'⟩|⟨ht',hi',hj'⟩
      · left; change outAddressM M D k t i j=_
        rw [hk',ht',hj',hi']
      · right; change outAddressM M D k t i j=_
        rw [hk',ht',hj',hi']

theorem output_regions_disjoint (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (I : M.Str) :
    ¬(OldAt M r m k t i j I ∧ LinkAt M r m k t i j) := by
  let F:=basic_facts M HV s
  rintro ⟨hold,hlink⟩
  obtain ⟨a,ha,b,hb,he,_⟩:=hlink
  have hge : M.le m k := by rw [he]; exact F.B8 _ _
  have hkm := hold.1
  exact hkm.2 (F.B7 _ _ hkm.1 hge)

end ATG.PaperIVBalanced1081
