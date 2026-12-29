import Std
namespace L2326

theorem first_witness_stable {A : Type} (v : A → Bool) (xs : List A)
    (a x : A) (h : xs.find? v = some x) :
    (xs ++ [a]).find? v = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    split at h
    · rename_i hy
      simp [h]
    · rename_i hy
      simp [ih h]

theorem added_true_witness_hit {A : Type} (v : A → Bool) (xs : List A)
    (a : A) (h : v a = true) :
    ((xs ++ [a]).find? v).isSome = true := by
  induction xs with
  | nil => simp [h]
  | cons y ys ih =>
    simp only [List.cons_append, List.find?_cons]
    split <;> simp [*]

theorem lex_no_to_yes (pre tail old new : Nat)
    (h : old < 2^tail) :
    pre*2^(tail+1) + old <
    pre*2^(tail+1) + 2^tail + new := by omega

theorem pair_mass_weak (xs : List (Nat × Nat))
    (h : ∀ z ∈ xs, z.1 ≤ z.2) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp
    omega

theorem pair_mass_strict (xs : List (Nat × Nat))
    (h : ∀ z ∈ xs, z.1 ≤ z.2)
    (hs : ∃ z ∈ xs, z.1 < z.2) :
    (xs.map Prod.fst).sum < (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y.1 ≤ y.2 := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨z,hz,hlt⟩ := hs
    rcases List.mem_cons.mp hz with hz | hz
    · subst z
      have hweak := pair_mass_weak xs ht
      omega
    · have hh := ih ht ⟨z,hz,hlt⟩
      omega

theorem potential_step_bound (p q cap : Nat) (h1 : p < q) (h2 : q ≤ cap) :
    p+1 ≤ cap := by omega

theorem actual_reply_safe {Val Hit : Prop}
    (h : Val → Hit) : ¬ Hit → ¬ Val :=
  fun hn hv => hn (h hv)

#print axioms first_witness_stable
#print axioms added_true_witness_hit
#print axioms lex_no_to_yes
#print axioms pair_mass_weak
#print axioms pair_mass_strict
#print axioms potential_step_bound
#print axioms actual_reply_safe
end L2326
