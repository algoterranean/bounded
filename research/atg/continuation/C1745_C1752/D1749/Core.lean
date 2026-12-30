import Std
def Satisfies {A C : Type} (eval : A → C → Prop) (F : List C) (a : A) : Prop :=
  ∀ c ∈ F, eval a c

theorem core_sound {A C : Type} (eval : A → C → Prop) (K F : List C)
    (hK : ∀ a, ¬ Satisfies eval K a) (hsub : ∀ c ∈ K, c ∈ F) :
    ∀ a, ¬ Satisfies eval F a := by
  intro a hF
  exact hK a (fun c hc => hF c (hsub c hc))

theorem stable_selected_row {R : Type} (old new : Nat → Nat → R)
    (path : List (Nat × Nat))
    (h : ∀ ij ∈ path, old ij.1 ij.2 = new ij.1 ij.2) :
    path.map (fun ij => old ij.1 ij.2) = path.map (fun ij => new ij.1 ij.2) := by
  apply List.map_congr_left
  exact h

theorem chain_unsat (n : Nat) (a : Nat → Prop)
    (h0 : a 0) (hs : ∀ j < n, a j → a (j+1)) (hn : ¬a n) : False := by
  have h : ∀ j ≤ n, a j := by
    intro j hj
    induction j with
    | zero => exact h0
    | succ j ih => exact hs j (by omega) (ih (by omega))
  exact hn (h n (by omega))

#print axioms core_sound
#print axioms stable_selected_row
#print axioms chain_unsat
