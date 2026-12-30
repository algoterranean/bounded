import Std
namespace D2330

-- Padded adaptive alphabets: actual residue belongs to the context's
-- enumerated list, hence has a legal index; impossible slots need no truth.
theorem actual_index_exists {A : Type} (xs : List A) (x : A) (hx : x ∈ xs)
    (cap : Nat) (hcap : xs.length ≤ cap) : ∃ i : Fin xs.length, i.val < cap ∧ xs.get i = x := by
  obtain ⟨i,h⟩ := List.mem_iff_get.mp hx
  exact ⟨i,Nat.lt_of_lt_of_le i.isLt hcap,h⟩

theorem same_context_same_label {C S : Type} (decode : C → Nat → S)
    (c c' : C) (j : Nat) (h : c = c') : decode c j = decode c' j := by rw [h]

theorem stable_low_branch {F W A : Type} (oracle : F → Option W)
    (f : F) (a a' : A) : (fun _ : A => oracle f) a = (fun _ : A => oracle f) a' := rfl

theorem first_bit_improves (pre k old new : Nat) (ho : old < 2^k) :
    pre*2^(k+1)+old < pre*2^(k+1)+2^k+new := by omega

theorem exponent_slots (a b : Nat) : 2^a * 2^b = 2^(a+b) := by simp [Nat.pow_add]

theorem safe_actual_label {W S : Type} (Val : W → Prop) (decode : S → W)
    (ss : List S) (s : S) (hs : s ∈ ss)
    (h : ∀ t ∈ ss, ¬ Val (decode t)) : ¬ Val (decode s) := h s hs

theorem paid_sum_bound (a b c d m : Nat) (h1 : a+b+c ≤ m) (h2 : m ≤ d) : a+b+c ≤ d :=
  Nat.le_trans h1 h2

#print axioms actual_index_exists
#print axioms same_context_same_label
#print axioms stable_low_branch
#print axioms first_bit_improves
#print axioms exponent_slots
#print axioms safe_actual_label
#print axioms paid_sum_bound
end D2330
