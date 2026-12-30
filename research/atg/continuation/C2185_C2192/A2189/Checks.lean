import Std
namespace A2189
theorem pointwise_cover_safe {W V I : Type} (F : W → Prop) (A : V → Prop)
 (t : I → W → V) (cover : ∀ w, F w → ∃ i, A (t i w))
 (omitted : ∀ v, ¬ A v) : ∀ w, ¬ F w := by
 intro w hw
 obtain ⟨i,hi⟩ := cover w hw
 exact omitted (t i w) hi
theorem finite_cover_to_choice {W V : Type} (A : V → Prop)
 (ts : List (W → V)) (w : W) (h : ∃ t, t ∈ ts ∧ A (t w)) :
 ∃ v, A v := by
 obtain ⟨t,ht,ha⟩ := h
 exact ⟨t w,ha⟩
theorem jointly_blocked_not_individually {S : Type} (safe : S → Prop)
 (x y z : S) (hx : safe x) (hy : safe y) (hz : ¬ safe z) :
 safe x ∧ safe y ∧ ¬ safe z := ⟨hx,hy,hz⟩
theorem truth_diagonal (b : Bool) : b ≠ !b := by
 cases b <;> decide
theorem bounded_candidates_complete {F C : Type} (negative : F → Prop)
 (valid : F → C → Prop) (list : F → List C)
 (h : ∀ f, negative f → ∃ c, c ∈ list f ∧ valid f c)
 (sound : ∀ f c, valid f c → negative f) (f : F) :
 negative f ↔ ∃ c, c ∈ list f ∧ valid f c := by
 constructor
 · exact h f
 · intro e
   obtain ⟨c,hc,hv⟩ := e
   exact sound f c hv
#print axioms pointwise_cover_safe
#print axioms finite_cover_to_choice
#print axioms jointly_blocked_not_individually
#print axioms truth_diagonal
#print axioms bounded_candidates_complete
end A2189
