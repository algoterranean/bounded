import Std
namespace Cycle1147

def greedy (R : List Bool → Bool) (p : List Bool) (n : Nat) : List Bool :=
  match n with
  | 0 => p
  | n+1 => greedy R (p ++ [R (p ++ [false])]) n

def follows (R : List Bool → Bool) (p : List Bool) : List Bool → Prop
  | [] => True
  | b::bs => R (p ++ [false]) = b ∧ follows R (p ++ [b]) bs

theorem greedy_follows (R : List Bool → Bool) (p xs : List Bool)
    (h : follows R p xs) : greedy R p xs.length = p ++ xs := by
  induction xs generalizing p with
  | nil => simp [greedy]
  | cons b bs ih =>
    change R (p ++ [false]) = b ∧ follows R (p ++ [b]) bs at h
    simp only [List.length_cons, greedy, h.1]
    rw [ih (p ++ [b]) h.2, List.append_assoc]
    rfl

def leftCoverage (R : List Bool → Bool) (p : List Bool) : List Bool → Prop
  | [] => True
  | b::bs => (b = true → R (p ++ [false]) = true) ∧ leftCoverage R (p ++ [b]) bs

def sound (R : List Bool → Bool) (V : List Bool → Prop) : Prop :=
  ∀ p, R p = true → ∀ s, ¬ V (p ++ s)

theorem sound_coverage_follows (R : List Bool → Bool) (V : List Bool → Prop)
    (hs : sound R V) (p xs : List Bool) (hv : V (p ++ xs))
    (hc : leftCoverage R p xs) : follows R p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    change (b = true → R (p ++ [false]) = true) ∧ leftCoverage R (p ++ [b]) bs at hc
    change R (p ++ [false]) = b ∧ follows R (p ++ [b]) bs
    constructor
    · cases b
      · cases hr : R (p ++ [false])
        · rfl
        · have h := hs (p ++ [false]) hr bs
          rw [List.append_assoc] at h
          exact False.elim (h hv)
      · exact hc.1 rfl
    · apply ih (p ++ [b])
      · simpa [List.append_assoc] using hv
      · exact hc.2

theorem complete_prefix_search (R : List Bool → Bool) (V : List Bool → Prop)
    (hs : sound R V) (w : List Bool) (hv : V w)
    (hc : leftCoverage R [] w) :
    greedy R [] w.length = w := by
  have h := sound_coverage_follows R V hs [] w (by simpa using hv) hc
  simpa using greedy_follows R [] w h

/-- A proof-carrying reduction to an internally negative anchor is sound
even for a newly adjoined witness, provided the same implication and
anchor-negativity persist in the extension. -/
theorem protected_refutation_sound {W U : Type} (A : U → Prop) (F : W → Prop)
    (T : W → U) (hA : ∀ u, ¬ A u) (hT : ∀ w, F w → A (T w)) :
    ∀ w, ¬ F w := fun w h => hA (T w) (hT w h)

theorem no_joint_amalgam {W U : Type} (F : W → Prop) (G : U → Prop)
    (noAnchor : ¬ ∃ w u, F w ∧ G u) :
    (∃ w, F w) → (∃ u, G u) → False := by
  rintro ⟨w,hw⟩ ⟨u,hu⟩
  exact noAnchor ⟨w,u,hw,hu⟩

theorem terminal_sound {W : Type} (V : W → Prop) (R : Bool) (w : W)
    (hR : R = true → ∀ x, ¬ V x)
    (hV : V w) : R = false := by
  cases h : R
  · rfl
  · exact False.elim (hR h w hV)

#print axioms greedy_follows
#print axioms sound_coverage_follows
#print axioms complete_prefix_search
#print axioms protected_refutation_sound
#print axioms no_joint_amalgam
#print axioms terminal_sound
end Cycle1147
