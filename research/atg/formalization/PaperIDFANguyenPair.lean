import PaperIDFARect
import PaperIIICNBarePow

/-! Nguyen (2008), Bounded Reverse Mathematics, (2.3) and Definition 2.20:
pair(x,y) = (x+y)(x+y+1)+2y, no division. All results below hold in
arbitrary models satisfying the actual V0 axioms. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel
noncomputable section
set_option maxHeartbeats 2000000

def ngBase (M : Model) (a : M.Num) : M.Num := M.mul a (suc M a)
def ngPair (M : Model) (x y : M.Num) : M.Num :=
  M.add (ngBase M (M.add x y)) (M.add y y)
def ngPairF (x y : E) : E := add (mul (add x y) (succ (add x y))) (add y y)

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem ng_base_mono (a b : M.Num) (h:M.le a b) : M.le (ngBase M a) (ngBase M b) := by
  unfold ngBase
  exact le_trans F B S _ _ _ (mul_mono F B S _ _ _ h)
    (mul_mono_left F B S _ _ _ (suc_le_suc F _ _ h))

theorem ng_base_step (a : M.Num) :
    ngBase M (suc M a)=M.add (ngBase M a) (M.add (suc M a) (suc M a)) := by
  unfold ngBase
  rw [suc_mul F B S,F.B6]
  -- (a+1)(a+2) = a(a+1)+a+(a+2)
  rw [add_assoc F B S,F.B4,suc_add F B S]

theorem ng_pair_upper (x y : M.Num) :
    strict M (ngPair M x y) (ngBase M (suc M (M.add x y))) := by
  have hy : M.le y (M.add x y) := by rw [add_comm F B S];exact F.B8 _ _
  have ha:=((F.B11 _ _).mp hy)
  have hD : strict M (M.add y y) (M.add (suc M (M.add x y)) (suc M (M.add x y))) :=
    strict_le_trans F B S _ _ _ (add_strict_right F B S _ _ y ha)
      (add_le_add_left F B S _ _ _ ha.1)
  unfold ngPair
  rw [ng_base_step F B S]
  exact add_strict_left F B S _ _ _ hD

theorem ng_pair_sum_order (x y u v : M.Num) (h:strict M (M.add x y) (M.add u v)) :
    strict M (ngPair M x y) (ngPair M u v) := by
  exact strict_le_trans F B S _ _ _ (ng_pair_upper F B S x y)
    (le_trans F B S _ _ _ (ng_base_mono F B S _ _ (suc_le_of_strict F _ _ h)) (F.B8 _ _))

theorem ng_pair_injective (x y u v : M.Num) (he:ngPair M x y=ngPair M u v) : x=u∧y=v := by
  have hSum:M.add x y=M.add u v := by
    apply Classical.byContradiction
    intro hn
    rcases F.B10 (M.add x y) (M.add u v) with h|h
    · exact (ng_pair_sum_order F B S x y u v ⟨h,hn⟩).2 he
    · exact (ng_pair_sum_order F B S u v x y ⟨h,Ne.symm hn⟩).2 he.symm
  have hDouble:M.add y y=M.add v v := by
    unfold ngPair at he
    rw [hSum] at he
    exact add_cancel_left F B S _ _ _ he
  have hY:y=v := by
    apply mul_cancel_pos F B S _ _ (nv M 2) (nv_strict F 0 2 (by decide))
    rw [mul_comm F B S y (nv M 2),mul_comm F B S v (nv M 2),two_mul F B S,two_mul F B S,hDouble]
  subst v
  exact ⟨add_cancel_right F B S _ _ _ hSum,rfl⟩

theorem ng_pair_bound (a x y : M.Num) (hx:M.le x a) (hy:strict M y a) :
    strict M (ngPair M x y) (ngPair M a a) := by
  apply ng_pair_sum_order F B S
  exact strict_le_trans F B S _ _ _ (add_strict_left F B S _ _ x hy)
    (add_le_add_right F B S _ _ a hx)

theorem ng_coord_le (x y : M.Num) : M.le y (ngPair M x y) := by
  unfold ngPair
  exact le_trans F B S _ _ _ (F.B8 y y) (by rw [add_comm F B S (ngBase M (M.add x y)) (M.add y y)];exact F.B8 _ _)

#print axioms ng_base_mono
#print axioms ng_base_step
#print axioms ng_pair_upper
#print axioms ng_pair_sum_order
#print axioms ng_pair_injective
#print axioms ng_pair_bound
#print axioms ng_coord_le
end
end PaperI.RelDFA
