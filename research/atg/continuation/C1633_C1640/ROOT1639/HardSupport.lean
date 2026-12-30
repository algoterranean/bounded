import Std
namespace ROOT1639
def Sub {X : Type} (S T : X → Prop) := ∀ x, S x → T x
def Union {X : Type} (S T : X → Prop) : X → Prop := fun x => S x ∨ T x
def Inter {X : Type} (S T : X → Prop) : X → Prop := fun x => S x ∧ T x
def Diff {X : Type} (S T : X → Prop) : X → Prop := fun x => S x ∧ ¬ T x
def Hard {X : Type} (Easy : (X → Prop) → Prop) (S : X → Prop) := ¬ Easy S

theorem hard_diff {X : Type} (Easy : (X → Prop) → Prop)
    (down : ∀ S T, Sub S T → Easy T → Easy S)
    (join : ∀ S T, Easy S → Easy T → Easy (Union S T))
    (S Bad : X → Prop) (hS : Hard Easy S) (hB : Easy Bad) :
    Hard Easy (Diff S Bad) := by
  intro hD
  apply hS
  apply down S (Union (Diff S Bad) Bad) _ (join _ _ hD hB)
  intro x hx
  classical
  by_cases hb : Bad x
  · exact Or.inr hb
  · exact Or.inl ⟨hx,hb⟩

theorem hard_choice {X : Type} (Easy : (X → Prop) → Prop)
    (down : ∀ S T, Sub S T → Easy T → Easy S)
    (join : ∀ S T, Easy S → Easy T → Easy (Union S T))
    (S T U : X → Prop) (hS : Hard Easy S) (cover : Sub S (Union T U)) :
    Hard Easy T ∨ Hard Easy U := by
  classical
  by_cases ht : Easy T
  · exact Or.inr (fun hu => hS (down S (Union T U) cover (join T U ht hu)))
  · exact Or.inl ht

theorem relative_bad_yields_easy {P W Z : Type}
    (S : P → Prop) (Val : P → W → Prop) (Neg : P → Prop)
    (J : P → Z → Prop) (w : P → W) (tr : P → W → Z)
    (sound : ∀ p u, S p → Neg p → Val p u → J p (tr p u)) :
    ∀ p, S p ∧ Neg p ∧ Val p (w p) → J p (tr p (w p)) := by
  rintro p ⟨hs,hn,hv⟩
  exact sound p (w p) hs hn hv

theorem all_pass_contradicts {P : Type} (Pass : P → Nat → Prop)
    (r : Nat) (win : ∀ p, ∃ i, i < r ∧ ¬ Pass p i)
    (p : P) (good : ∀ i, i < r → Pass p i) : False := by
  obtain ⟨i,hi,hnot⟩ := win p
  exact hnot (good i hi)

#print axioms hard_diff
#print axioms hard_choice
#print axioms relative_bad_yields_easy
#print axioms all_pass_contradicts
end ROOT1639
