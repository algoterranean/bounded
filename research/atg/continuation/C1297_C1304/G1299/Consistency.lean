import Std

namespace G1299

/-- Characteristic-two discrepancy identity for two copies of one AND gate. -/
theorem and_difference (a b c d : Bool) :
    Bool.xor (a && b) (c && d) =
      Bool.xor (Bool.xor a c && b) (c && Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem xor_difference (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
      Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem and_copy_consistency (a b c d z z' : Bool)
    (ha : a = c) (hb : b = d) (hz : z = (a && b))
    (hz' : z' = (c && d)) : z = z' := by
  rw [hz, hz', ha, hb]

theorem split_inconsistent {α : Type} (R : α → Prop) (coord : α → Bool)
    (h : ∀ a b, R a → R b → coord a = coord b) :
    ¬ ∃ a b, R a ∧ R b ∧ coord a = false ∧ coord b = true := by
  rintro ⟨a,b,ha,hb,ha0,hb1⟩
  have e := h a b ha hb
  rw [ha0,hb1] at e
  contradiction

#print axioms and_difference
#print axioms xor_difference
#print axioms and_copy_consistency
#print axioms split_inconsistent
end G1299
