import Std
namespace R3049
abbrev Row (n : Nat) := Bool × (Fin n → Bool) × (Fin n → Bool)
def Clause {n : Nat} (p : Row n) (x : Fin n → Bool) : Prop :=
  p.1 = true ∨ ∃ j, (p.2.1 j = true ∧ x j = true) ∨
    (p.2.2 j = true ∧ x j = false)
def Eval {n m : Nat} (a : Fin m → Row n) (x : Fin n → Bool) : Prop :=
  ∀ i, Clause (a i) x
def Matrix {n m : Nat} (a : Fin m → Row n) (z w : Fin n → Bool) : Prop :=
  Eval a w ∧ ¬ Eval a z

theorem synthesis_false {n m : Nat} (a : Fin m → Row n) :
    ∃ z, ∀ w, ¬ Matrix a z w := by
  classical
  by_cases h : ∃ w, Eval a w
  · obtain ⟨z,hz⟩ := h
    exact ⟨z,fun _ hw => hw.2 hz⟩
  · exact ⟨fun _ => false,fun w hw => h ⟨w,hw.1⟩⟩

theorem selector_correct {n m : Nat} (s : (Fin m → Row n) → Fin n → Bool)
    (h : ∀ a w, ¬ Matrix a (s a) w) (a : Fin m → Row n) :
    Eval a (s a) ↔ ∃ w, Eval a w := by
  constructor
  · exact fun h => ⟨s a,h⟩
  · intro hex
    obtain ⟨w,hw⟩ := hex
    classical
    exact Classical.byContradiction (fun hn => h a w ⟨hw,hn⟩)

theorem witnessed_negative {n m : Nat} (s : (Fin m → Row n) → Fin n → Bool)
    (h : ∀ a w, ¬ Matrix a (s a) w) (a : Fin m → Row n)
    (hz : ¬ Eval a (s a)) (w : Fin n → Bool) : ¬ Eval a w :=
  fun hw => h a w ⟨hw,hz⟩

theorem encode_active_row {n : Nat} (P N : Fin n → Bool) (x : Fin n → Bool) :
    Clause (false,P,N) x ↔ ∃ j, (P j = true ∧ x j = true) ∨ (N j = true ∧ x j = false) := by
  simp [Clause]
theorem encode_disabled_row {n : Nat} (P N : Fin n → Bool) (x : Fin n → Bool) :
    Clause (true,P,N) x := Or.inl rfl

theorem active_empty_false {n : Nat} (x : Fin n → Bool) :
    ¬ Clause (false,fun _ => false,fun _ => false) x := by
  simp [Clause]

theorem active_both_true {n : Nat} (x : Fin n → Bool) (j : Fin n)
    (P N : Fin n → Bool) (hp : P j = true) (hn : N j = true) :
    Clause (false,P,N) x := by
  right
  cases h:x j
  · exact ⟨j,Or.inr ⟨hn,h⟩⟩
  · exact ⟨j,Or.inl ⟨hp,h⟩⟩

#print axioms synthesis_false
#print axioms selector_correct
#print axioms witnessed_negative
#print axioms encode_active_row
#print axioms encode_disabled_row
#print axioms active_empty_false
#print axioms active_both_true
end R3049
