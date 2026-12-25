import MixedGateNetwork
import OppositeModAsymptotic

/-! Full ordinary finite gate-tree separation, with quantified uniform
depth and polynomial fan bounds, for the actual variable-arity syntax.
Inputs may be relabeled to arbitrary read slots or constant false. -/
namespace ATG.MixedGateNetwork
open ATG.MixedGateCompiler ATG.BooleanFieldApprox ATG.PolynomialApproxComposition
open ATG.OppositeModNetwork ATG.BooleanTensorLower ATG.ResidueCharacterApprox
noncomputable section

variable (p q : Nat) [Fact p.Prime] [Fact q.Prime]

theorem eventual_mixed_mod_impossible (hpq : p≠q) (C B D : Nat) :
    ∃ N₀, ∀ n≥N₀, ∀ K (g : MG) (R : Nat→Nat→Option (Fin n⊕Fin q)),
      K+2≤C*(n+1)^B → depthBound D g → fanBound K g →
      ¬ ∀ x : (Fin n⊕Fin q)→Bool,
        holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨N₀,hN⟩ := eventual_parameters p q (C^D) (B*D) D (Fact.out : p.Prime).two_le
  refine ⟨N₀,fun n hn K g R hK hd hf htrue=>?_⟩
  obtain ⟨r,d,s,hr,hdegree,hgap,hwidth,hsmall⟩ := hN n hn
  let N := toNetwork p K R g
  have hdepth : depth p N≤D := depth_toNetwork p K R g D hd
  have hsize : size p N≤C^D*(n+1)^(B*D) := by
    calc
      _ ≤ (K+2)^D := networkSize p K N D hdepth
      _ ≤ (C*(n+1)^B)^D := Nat.pow_le_pow_left hK _
      _ = _ := by rw [mul_pow,pow_mul]
  have hdeg : (r*(p-1))^(depth p N)≤d := by
    have hbase : 0<r*(p-1) := Nat.mul_pos hr (by have := (Fact.out : p.Prime).two_le; omega)
    exact (Nat.pow_le_pow_right hbase hdepth).trans hdegree
  have hsmall' : 8*q*size p N<3*p^r := (Nat.mul_le_mul_left _ hsize).trans_lt hsmall
  have hgap' : d+s+s<Fintype.card (Fin n) := by simpa using hgap
  have hwidth' : 16*(Fintype.card (Fin n)-2*s-1)^2≤Fintype.card (Fin n)/2+1 := by simpa using hwidth
  apply finite_mod_impossible p q hpq N r d s hr hdeg hgap' hwidth' hsmall'
  intro x
  rw [toNetwork_value p K r R x _ (fun _ _=>Iff.rfl) g hf]
  simp only [enc,htrue]

theorem weight_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A≃B) (x : B→Bool) : weight (x∘e)=weight x := by
  classical
  let f : {i : A // (x∘e) i=true} ≃ {j : B // x j=true} :=
    { toFun := fun i=>⟨e i.val,i.property⟩
      invFun := fun j=>⟨e.symm j.val,by simpa using j.property⟩
      left_inv := fun i=>Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j=>Subtype.ext (e.apply_symm_apply j.val) }
  simpa [weight,Fintype.card_subtype] using Fintype.card_congr f

theorem eventual_mixed_mod_impossible_fin (hpq : p≠q) (C B D : Nat) :
    ∃ N₀, ∀ L≥N₀, ∀ K (g : MG) (R : Nat→Nat→Option (Fin L)),
      K+2≤C*(L+1)^B → depthBound D g → fanBound K g →
      ¬ ∀ x : Fin L→Bool,
        holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨N₀,hN⟩ := eventual_mixed_mod_impossible p q hpq (C*(q+1)^B) B D
  refine ⟨N₀+q,fun L hL K g R hK hD hF htrue=>?_⟩
  let n:=L-q
  have hn : n≥N₀ := by omega
  have heq : n+q=L := by omega
  let e : Fin n⊕Fin q ≃ Fin L := finSumFinEquiv.trans (finCongr heq)
  let R' : Nat→Nat→Option (Fin n⊕Fin q) := fun j i=>(R j i).map e.symm
  have hK' : K+2≤(C*(q+1)^B)*(n+1)^B := by
    calc
      _ ≤ C*(L+1)^B := hK
      _ ≤ C*((q+1)*(n+1))^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = _ := by rw [mul_pow]; ac_rfl
  apply hN n hn K g R' hK' hD hF
  intro x
  have hslot : (fun j i=>∃ a,R' j i=some a ∧ x a=true) =
      (fun j i=>∃ a,R j i=some a ∧ (x∘e.symm) a=true) := by
    funext j i
    apply propext
    simp only [R',Option.map_eq_some_iff,Function.comp_apply]
    constructor
    · rintro ⟨a,⟨b,hb,rfl⟩,hx⟩; exact ⟨b,hb,hx⟩
    · rintro ⟨b,hb,hx⟩; exact ⟨e.symm b,⟨b,hb,rfl⟩,hx⟩
  rw [hslot,htrue]
  rw [weight_equiv e.symm x]

#print axioms eventual_mixed_mod_impossible
#print axioms weight_equiv
#print axioms eventual_mixed_mod_impossible_fin
end
end ATG.MixedGateNetwork
