import Std
namespace L2310

theorem residual_cover_defeats {Port Row Word Desc Reply : Type}
    (valid : Row → Word → Prop) (base : Row → Prop)
    (cover : Desc → Row → Prop) (ds : Port → List Desc)
    (activated : Row → Prop)
    (Q : Port → Row → Word → Reply → Prop)
    (reply : Port → Row → Reply)
    (hY : ∀ p r w, (base r ∨ ∃ d ∈ ds p, cover d r) → Q p r w (reply p r))
    (hN : ∀ p r w, ¬valid r w → Q p r w (reply p r))
    (p : Port) (act : ∀ r w, valid r w → activated r)
    (fit : ∀ r, activated r → ¬base r → ∃ d ∈ ds p, cover d r)
    (r : Row) (w : Word) : Q p r w (reply p r) := by
  classical
  by_cases hv : valid r w
  · apply hY
    by_cases hb : base r
    · exact Or.inl hb
    · exact Or.inr (fit r (act r w hv) hb)
  · exact hN p r w hv

theorem unique_word_at_width {Row Word : Type}
    (V : Row → Word → Prop) (forces : Row → Word)
    (hu : ∀ r w, V r w → w = forces r)
    (r s : Row) (w : Word)
    (h : forces r ≠ forces s)
    (hr : V r w) (hs : V s w) : False :=
  h ((hu r w hr).symm.trans (hu s w hs))

theorem period_reuses_prefix (n m : Nat) :
    (List.replicate n true).length = n ∧
    (List.replicate m true).length = m ∧
    2*([true] : List Bool).length+2 = 4 := by simp

theorem unequal_width_different_words (n m : Nat) (h : n ≠ m) :
    List.replicate n true ≠ List.replicate m true := by
  intro he
  exact h (by simpa using congrArg List.length he)

theorem forced_prefix_bad (b : Bool) :
    !(b) ≠ b := by cases b <;> decide

theorem paid_descriptor_basis (M r b : Nat)
    (h : r*(2*b+2) ≤ M) (C : List (List Bool))
    (hs : C.length ≤ r) (hl : ∀ w ∈ C, w.length ≤ b) :
    (C.map (fun w => 2*w.length+2)).sum ≤ M := by
  have hB : (C.map (fun w => 2*w.length+2)).sum ≤ C.length*(2*b+2) := by
    induction C with
    | nil => simp
    | cons w ws ih =>
      have hw := hl w (by simp)
      have htail : ∀ v ∈ ws, v.length ≤ b := fun v hv => hl v (List.mem_cons_of_mem w hv)
      have ht := ih (by simp at hs; omega) htail
      simp [List.length_cons, Nat.add_mul]
      omega
  exact Nat.le_trans hB (Nat.le_trans (Nat.mul_le_mul_right _ hs) h)

#print axioms residual_cover_defeats
#print axioms unique_word_at_width
#print axioms period_reuses_prefix
#print axioms unequal_width_different_words
#print axioms forced_prefix_bad
#print axioms paid_descriptor_basis
end L2310
