import Std
namespace A2317

def syndromePass : List Bool → Bool
  | [] => true
  | s::ss => !s && syndromePass ss

theorem all_zero_survives : ∀ xs : List Bool, (∀ x ∈ xs, x = false) → syndromePass xs = true := by
  intro xs
  induction xs with
  | nil => intro h; rfl
  | cons s ss ih =>
    intro h
    have hs := h s (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [syndromePass,hs,ht]

theorem nonzero_kills : ∀ xs : List Bool, true ∈ xs → syndromePass xs = false := by
  intro xs
  induction xs with
  | nil => simp
  | cons s ss ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · subst s; simp [syndromePass]
    · simp [syndromePass, ih h]

-- Any row-local measured hash yielding 1 on each previous witness rules
-- them out, without demanding a phase for unobserved future columns.
theorem one_sided {W : Type} (measure : W → List Bool) (w : W)
    (own : ∀ x ∈ measure w, x=false) (prev : List W)
    (bad : ∀ v ∈ prev, true ∈ measure v) :
    syndromePass (measure w) = true ∧
      ∀ v ∈ prev, syndromePass (measure v) = false :=
  ⟨all_zero_survives _ own, fun v hv => nonzero_kills _ (bad v hv)⟩

-- A parity fingerprint assigning every bad vector value 1 cannot
-- survive an odd dependency (the finite additive ideal obstruction).
def xorList : List Bool → Bool
  | [] => false
  | b::bs => xor b (xorList bs)

theorem xor_ones (n : Nat) : xorList (List.replicate n true) = (n%2==1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [xorList,ih]
    have hm : n%2 = 0 ∨ n%2=1 := by omega
    rcases hm with h|h <;> simp [h] <;> omega

theorem odd_dependency (n : Nat) (odd : n%2=1)
    (hz : xorList (List.replicate n true) = false) : False := by
  rw [xor_ones,odd] at hz
  contradiction

theorem budget (r q b M : Nat) (h : r*(q+1)*(2*b+2) ≤ M) :
    r*(2*b+2) ≤ M := by
  have hr : r ≤ r*(q+1) := Nat.le_mul_of_pos_right r (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hr) h

#print axioms all_zero_survives
#print axioms nonzero_kills
#print axioms one_sided
#print axioms xor_ones
#print axioms odd_dependency
#print axioms budget
end A2317
