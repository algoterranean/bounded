import Std
namespace Z2115
def gate (x y z : Bool) : Prop :=
  (x || y || !z)=true ∧
  (x || !y || z)=true ∧
  (!x || y || z)=true ∧
  (!x || !y || !z)=true
theorem gate_exact (x y z : Bool) : gate x y z ↔ z=Bool.xor x y := by
  unfold gate; cases x <;> cases y <;> cases z <;> decide
theorem duplicate_high_bit (a b x : Bool) :
    Bool.xor (Bool.xor a x) (Bool.xor b x)=Bool.xor a b := by
  cases a <;> cases b <;> cases x <;> decide
theorem single_high_bit (a b x : Bool) :
    Bool.xor (Bool.xor a x) b=Bool.xor (Bool.xor a b) x := by
  cases a <;> cases b <;> cases x <;> decide
theorem fixed_row_add (a b c u v : Bool)
    (h : c=Bool.xor a b) (ha:a=u) (hb:b=v) : c=Bool.xor u v := by
  simp [h,ha,hb]
theorem constant_conflict (z : Bool) (hz : z=false) (ho:z=true) : False := by
  rw [hz] at ho; contradiction
theorem guard_elimination (G X : Prop) (a : ¬(G ∧ X)) (b : ¬(G ∧ ¬X)) : ¬G := by
  intro h
  by_cases hx : X
  · exact a ⟨h,hx⟩
  · exact b ⟨h,hx⟩
theorem specialize_taut_left (A B X : Prop) (ha : A ∨ X)
    (hn : ¬X → A) (hb : B ∨ ¬X) : A ∨ B :=
  hb.elim Or.inr (fun h=>Or.inl (hn h))
theorem specialize_taut_right (A B X : Prop) (ha : A∨X)
    (hb : B∨¬X) (hp : X→B) : A∨B :=
  ha.elim Or.inl (fun h=>Or.inr (hp h))
theorem zero_lift_negative {X Y : Type} (old : X→Prop) (lifted : Y→Prop)
    (inc : X→Y) (h : ∀ x, old x→lifted (inc x)) (no : ¬∃ y,lifted y) :
    ¬∃ x,old x := fun ⟨x,hx⟩=>no ⟨inc x,h x hx⟩
#print axioms gate_exact
#print axioms duplicate_high_bit
#print axioms single_high_bit
#print axioms fixed_row_add
#print axioms constant_conflict
#print axioms guard_elimination
#print axioms specialize_taut_left
#print axioms specialize_taut_right
#print axioms zero_lift_negative
end Z2115
