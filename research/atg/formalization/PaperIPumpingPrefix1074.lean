import PaperIPumpingWidth1073

/-! Bounded MSB-first binary field prefix values from a supplied final
power of two. Uses genuine bounded CN graph and division, never EXP. -/
namespace ATG.PaperIPumpingPrefix1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATG.PaperIPumpingModelParse1073

def Pref (M : Model) (ss : SEnv M) (w z a t x : M.Num) : Prop :=
  ∃ k,M.le k w ∧ M.add t k=w ∧ ∃ b,M.le b z ∧ Rel M cnExp ss k b ∧
    ∃ r,M.le r z ∧ QRM M a b x r

def prefAt (w z a t x : E) : P :=
  ex w fun k=>conj [eq (add t k) w,ex z fun b=>conj [GraphAt cnExp k b,
    ex z fun r=>conj [eq a (add (mul b x) r),lt r b]]]

def prefFormula : Formula := prefAt (free 0) (free 1) (free 2) (free 3) (free 4) 0

theorem prefFormula_eval (M : Model) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss prefFormula ↔ Pref M ss (ns 0) (ns 1) (ns 2) (ns 3) (ns 4) := by
  simp only [prefFormula,prefAt,Pref,ex,conj,free,eq,add,mul,lt,GrammarParseFormula.and,
    Eval,evalTerm,push,graphAt_eval,
    ATGPaperIIICNBare.QRM,strict,V0.lt,and_true]

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem pref_total (w z a t : M.Num) (hpow : Rel M cnExp ss w z)
    (ht : M.le t w) :
    ∃ x,M.le x a ∧ Pref M ss w z a t x := by
  obtain ⟨k,hk⟩ := (le_difference A HV ss t w).mp ht
  have hkw : M.le k w := by rw [←hk,add_comm A HV ss]; exact A.B8 _ _
  obtain ⟨b,hbz,hb⟩ := powers_below A HV ss cnExp (cn_graphLaws M HV ss) w z hpow k hkw
  obtain ⟨x,hxa,r,hr,hqr⟩ := divmod_total A HV ss a b ((cn_graphLaws M HV ss).pos _ _ hb)
  exact ⟨x,hxa,k,hkw,hk,b,hbz,hb,r,le_trans A HV ss _ _ _ hr hbz,hqr⟩

theorem pref_unique (w z a t x y : M.Num) (hx : Pref M ss w z a t x)
    (hy : Pref M ss w z a t y) : x=y := by
  obtain ⟨k,hk,he,b,hbz,hb,r,hr,hq⟩ := hx
  obtain ⟨k',hk',he',b',hbz',hb',r',hr',hq'⟩ := hy
  have hK := add_cancel_left A HV ss t k k' (he.trans he'.symm)
  subst k'
  have hB := cn_functional A HV ss k b b' hb hb'
  subst b'
  exact (qr_unique A HV ss a b x r y r' hq hq').1

theorem pref_start (w z a : M.Num) (hpow : Rel M cnExp ss w z)
    (ha : strict M a z) : Pref M ss w z a M.zero M.zero := by
  exact ⟨w,le_refl A _,zero_add A HV ss w,z,le_refl A _,hpow,a,ha.1,
    ⟨by rw [A.B5,zero_add A HV ss],ha⟩⟩

theorem pref_end (w z a : M.Num) (hpow : Rel M cnExp ss w z) :
    Pref M ss w z a w a := by
  have hz1 := one_le_positive A HV ss _ ((cn_graphLaws M HV ss).pos _ _ hpow)
  exact ⟨M.zero,A.B9 _,A.B3 _,M.one,hz1,cn_zero M ss,M.zero,A.B9 _,
    ⟨by rw [ATGPaperIIIBitGuardModel.one_mul A HV ss,A.B3],one_positive A HV ss⟩⟩

theorem pref_step (w z a t x y : M.Num) (hx : Pref M ss w z a t x)
    (hy : Pref M ss w z a (suc M t) y) :
    y=M.add x x ∨ y=suc M (M.add x x) := by
  obtain ⟨k,hk,hTK,b,hbz,hb,r,hr,hqr⟩ := hx
  obtain ⟨k',hk',hTK',b',hbz',hb',r',hr',hqr'⟩ := hy
  have hK : k=suc M k' := by
    apply add_cancel_left A HV ss t
    rw [hTK,←hTK',suc_add A HV ss,A.B4]
  subst k
  have hB := cn_functional A HV ss (suc M k') b (M.add b' b') hb (cn_forward A HV ss _ _ hb')
  subst b
  by_cases he : M.le b' r
  · obtain ⟨u,hu⟩ := (le_difference A HV ss b' r).mp he
    have hul : strict M u b' := by
      apply strict_cancel_add_left A HV ss b'
      rw [hu]
      exact hqr.2
    have hh : QRM M a b' (suc M (M.add x x)) u := by
      refine ⟨?_,hul⟩
      rw [hqr.1,A.B6,mul_add A HV ss,add_mul A HV ss,←hu]
      letI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
      ac_rfl
    exact Or.inr (qr_unique A HV ss a b' y r' _ _ hqr' hh).1
  · have hlt : strict M r b' := by
      rcases A.B10 r b' with h|h
      · exact ⟨h,fun heq=>he (heq ▸ le_refl A _)⟩
      · exact False.elim (he h)
    have hh : QRM M a b' (M.add x x) r := by
      refine ⟨?_,hlt⟩
      rw [hqr.1,mul_add A HV ss,add_mul A HV ss]
    exact Or.inl (qr_unique A HV ss a b' y r' _ _ hqr' hh).1

theorem pref_value_le (w z a t x : M.Num) (h : Pref M ss w z a t x) :
    M.le x a := by
  obtain ⟨k,hk,he,b,hbz,hb,r,hr,hq⟩ := h
  have hbpos := ((cn_graphLaws M HV ss).pos _ _ hb)
  exact le_trans A HV ss _ _ _ (mul_le_of_pos_left A HV ss b x hbpos) (hq.1.symm ▸ A.B8 _ _)

#print axioms prefFormula_eval
#print axioms pref_total
#print axioms pref_unique
#print axioms pref_start
#print axioms pref_end
#print axioms pref_step
#print axioms pref_value_le
end ATG.PaperIPumpingPrefix1074
