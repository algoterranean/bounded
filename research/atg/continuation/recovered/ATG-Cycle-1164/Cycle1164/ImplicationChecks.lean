import Std
set_option autoImplicit false
namespace Review14
-- Propositional composition of the separately justified complexity lemmas.
variable (A C N P I : Prop)
theorem algebraic_route_subsumed
    (availability : A → N)
    (certificate : A → C → P) (h : A ∧ C ∧ I) : N ∧ P ∧ I :=
  ⟨availability h.1,certificate h.1 h.2.1,h.2.2⟩

theorem equivalence_given_algebraic_collapse
    (forward : A → C → P) (reverse : P → C) (ha : A) : C ↔ P :=
  ⟨forward ha,reverse⟩

theorem redundant_base (neq : Prop) (b : Prop) (h : b → neq) : (neq ∧ b) ↔ b :=
  ⟨And.right,fun hb => ⟨h hb,hb⟩⟩

-- Padding alignment: a hard length in [x,Cx] fits into a
-- larger n-bit input when n≥2Cx, and is linear in the base x.
theorem hard_padding_alignment (x C l n : Nat)
    (hlo : x ≤ l) (hhi : l ≤ C*x) (hn : 2*(C*x) ≤ n) :
    x ≤ l ∧ 2*l ≤ n :=
  ⟨hlo,Nat.le_trans (Nat.mul_le_mul_left 2 hhi) hn⟩

#print axioms algebraic_route_subsumed
#print axioms equivalence_given_algebraic_collapse
#print axioms redundant_base
#print axioms hard_padding_alignment
end Review14
