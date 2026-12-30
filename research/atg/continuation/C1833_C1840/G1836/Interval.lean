import Std
namespace G1836

theorem mandatory {I : Type} (C : (I → Bool) → Bool)
    (mono : ∀ v w, (∀ i, v i = true → w i = true) → C v = true → C w = true)
    (v w : I → Bool) (neg : C w = false)
    (sub : ∀ i, v i = true → w i = true) :
    C v = false := by
  cases h : C v
  · rfl
  · have hp := mono v w sub h
    simp [neg] at hp

theorem chain (U V : Nat → Prop) (disj : ∀ i, U i → V i → False)
    (a d : Nat) (start : U a)
    (edge : ∀ i, a ≤ i → i < a+d → V i ∨ U (i+1)) :
    U (a+d) := by
  induction d with
  | zero => exact start
  | succ d ih =>
    have u : U (a+d) := ih (fun i h1 h2 => edge i h1 (by omega))
    cases edge (a+d) (by omega) (by omega) with
    | inl hv => exact False.elim (disj _ u hv)
    | inr hu => exact hu

theorem endpoint_contradiction (U V : Nat → Prop)
    (disj : ∀ i, U i → V i → False)
    (a d : Nat) (start : U a) (finish : V (a+d))
    (edge : ∀ i, a ≤ i → i < a+d → V i ∨ U (i+1)) : False :=
  disj _ (chain U V disj a d start edge) finish

theorem exterior_monotone {I : Type} (C : (I → Bool) → Bool)
    (mono : ∀ v w, (∀ i, v i = true → w i = true) → C v = true → C w = true)
    (v w : I → Bool) (h : C v = true)
    (sub : ∀ i, v i = true → w i = true) : C w = true :=
  mono v w sub h

#print axioms mandatory
#print axioms chain
#print axioms endpoint_contradiction
#print axioms exterior_monotone
end G1836
