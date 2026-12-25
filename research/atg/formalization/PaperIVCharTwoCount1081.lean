import PaperIVCharTwoField1081
namespace ATG.PaperIVCharTwoField1081
open Polynomial ATG.PaperIVCoordinate1077
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Irreducible quad) := ⟨quad_irreducible⟩

def ternaryDegree (n m : ℕ) := 3^(4*(n+m)+1)
theorem ternary_no_wrap {n m : ℕ} (F : CNF3 n m) :
    (literalWeights F).sum < ternaryDegree n m ∧
      digitCode (targetDigits n m) < ternaryDegree n m := by
  have h := no_wrap_degree F
  have hle : extensionDegree n m ≤ ternaryDegree n m :=
    Nat.pow_le_pow_left (by decide) _
  exact ⟨h.1.trans_le hle,h.2.trans_le hle⟩
def ternaryModulus (n m : ℕ) : F4[X] := X^(ternaryDegree n m)-C a4
theorem ternaryModulus_irreducible (n m : ℕ) : Irreducible (ternaryModulus n m) :=
  F4_binomial (4*(n+m)+1)
theorem ternaryModulus_monic (n m : ℕ) : (ternaryModulus n m).Monic :=
  monic_X_pow_sub_C _ (by unfold ternaryDegree; positivity)

def parityCoordinate {n m : ℕ} (F : CNF3 n m) : F4 :=
  let g := ternaryModulus n m
  ((AdjoinRoot.modByMonicHom (ternaryModulus_monic n m))
    (AdjoinRoot.mk g (generating (R:=F4) (literalWeights F)))).coeff
    (digitCode (targetDigits n m))

theorem parityCoordinate_correct {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    parityCoordinate F = (Fintype.card (SatAssignments (clauseTally F)) : F4) := by
  dsimp only [parityCoordinate]
  rw [AdjoinRoot.modByMonicHom_mk]
  change ((generating (R:=F4) (literalWeights F) %ₘ
    (X^(ternaryDegree n m)-C a4)).coeff (digitCode (targetDigits n m))) = _
  rw [generating_no_wrap _ _ _ (ternary_no_wrap F).1]
  exact coefficient_cnf_count F

def parityBase (x : F4) : ZMod 2 :=
  ((AdjoinRoot.modByMonicHom quad_monic) x).coeff 0
theorem parityBase_natCast (v : ℕ) : parityBase (v:F4) = (v:ZMod 2) := by
  have hc : (v : F4) = AdjoinRoot.mk quad (C (v : ZMod 2)) := by
    rw [AdjoinRoot.mk_C]
    exact (map_natCast (AdjoinRoot.of quad) v).symm
  have hd : (C (v:ZMod 2)).degree < quad.degree := by
    apply lt_of_le_of_lt degree_C_le
    rw [(degree_eq_iff_natDegree_eq_of_pos (by decide : 0<2)).mpr quad_degree]
    norm_num
  unfold parityBase
  rw [hc,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff quad_monic).mpr hd]
  simp

theorem parity_true_field_query {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    (parityBase (parityCoordinate F)).val =
      Fintype.card (SatAssignments (clauseTally F)) % 2 := by
  rw [parityCoordinate_correct,parityBase_natCast]
  exact ZMod.val_natCast _ _

#print axioms ternary_no_wrap
#print axioms ternaryModulus_irreducible
#print axioms ternaryModulus_monic
#print axioms parityCoordinate_correct
#print axioms parityBase_natCast
#print axioms parity_true_field_query
end
end ATG.PaperIVCharTwoField1081
