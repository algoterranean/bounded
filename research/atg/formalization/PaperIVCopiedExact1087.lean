import PaperIVCopiedPoints1087

/-! Concrete field for the copied F5 family: no supplied splitting
extension, with all normalized points and nonsingular Jacobians. -/
namespace ATG.PaperIVPowerChain1087
open Polynomial
open ATG.PaperIVGeneralDegree1087 ATG.FivePowerPath ATG.FivePowerDegree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem witness_field_splits (n:Nat):
    ((polynomial n : (ZMod 5)[X]).map (algebraMap (ZMod 5) (WitnessField n))).Splits :=by
  have horder:orderOf (2:ZMod 5)=Fintype.card (ZMod 5)-1:=by
    have h:=two_root_order (K:=ZMod 5) (r:=2) 0 (by norm_num)
    simpa [ZMod.card] using h
  have hsupport (p:Nat)(hp:p.Prime)(h:p∣2):p∣Fintype.card (ZMod 5)-1:=by
    have he:p=2:=((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one
    subst p;decide
  obtain ⟨hi,hsp,hcard⟩:=power_chain_quotient_splits 2 (n+1) (by decide)
    hsupport (by intro _;decide) (2:ZMod 5) horder (by decide)
  exact hsp

theorem concrete_copied_F5 (n:Nat):
    Nat.card (CopiedPoint n (2:WitnessField n))=2^(n+1) ∧
    ∀ z:CopiedPoint n (2:WitnessField n),
      ∃ y:Point n 2 (2:WitnessField n),copiedPoint y.val=z.val ∧
        Matrix.det (copiedJacobian n 2 y.val)≠0 :=by
  refine ⟨?_,?_⟩
  · simpa using (copied_F5_point_card (E:=WitnessField n) n (witness_field_splits n))
  · intro z
    have h2: (2:WitnessField n)≠0:=(characteristic_five_constants (WitnessField n)).1
    exact copied_point_transverse n 2 h2 h2 z

#print axioms witness_field_splits
#print axioms concrete_copied_F5
end ATG.PaperIVPowerChain1087
