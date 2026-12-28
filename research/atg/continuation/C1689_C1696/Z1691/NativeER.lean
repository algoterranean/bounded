import Std
namespace Z1691

/-- Exact signed pivot deletion and union preserve truth of clauses. -/
theorem resolve_sound (p : Bool) (a b : Prop)
    (h₁ : p = true ∨ a) (h₂ : p = false ∨ b) : a ∨ b := by
  cases p <;> simp_all

/-- Fresh signed-AND definition has exactly its three intended clauses. -/
theorem and_extension (a b : Bool) :
    ((a && b) = false ∨ a = true) ∧
    ((a && b) = false ∨ b = true) ∧
    ((a && b) = true ∨ a = false ∨ b = false) := by
  cases a <;> cases b <;> decide

theorem and_extension_reverse (a b z : Bool)
    (h : (z = false ∨ a = true) ∧ (z = false ∨ b = true) ∧
      (z = true ∨ a = false ∨ b = false)) : z = (a && b) := by
  cases z <;> cases a <;> cases b <;> simp_all

/-- Single logical tape's symbol update is genuinely local. -/
def updateSym (head j : Nat) (old new : Nat) : Nat :=
  if j = head then new else old

theorem unchanged_nonhead (head j old new : Nat) (h : j ≠ head) :
    updateSym head j old new = old := by simp [updateSym,h]

theorem write_at_head (head old new : Nat) :
    updateSym head head old new = new := by simp [updateSym]

/-- Left saturation at logical origin. -/
theorem left_head_local (h j : Nat) :
    j = h - 1 ↔ (h = 0 ∧ j = 0) ∨ h = j + 1 := by omega

/-- Right head flag comes from previous physical block. -/
theorem right_head_local (h j : Nat) :
    j = h + 1 ↔ 0 < j ∧ j - 1 = h := by omega

#print axioms resolve_sound
#print axioms and_extension
#print axioms and_extension_reverse
#print axioms unchanged_nonhead
#print axioms write_at_head
#print axioms left_head_local
#print axioms right_head_local
end Z1691
