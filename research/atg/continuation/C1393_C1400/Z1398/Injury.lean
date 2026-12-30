import Lean

theorem wrapper_old_no_preserved {F : Type} (oldNO mark : F → Prop)
    (f : F) (h : oldNO f) : mark f ∨ oldNO f := Or.inr h

theorem wrapper_old_witness_yes {F W : Type}
    (oldNO mark : F → Prop) (V : F → W → Prop)
    (safeOld : ∀ f w, oldNO f → ¬V f w)
    (safeMark : ∀ f w, mark f → ¬V f w)
    (f : F) (w : W) (hv : V f w) : ¬(mark f ∨ oldNO f) := by
  intro h
  rcases h with hm | hn
  · exact safeMark f w hm hv
  · exact safeOld f w hn hv

theorem wrapper_no_safe {F W : Type}
    (oldNO mark : F → Prop) (V : F → W → Prop)
    (safeOld : ∀ f w, oldNO f → ¬V f w)
    (safeMark : ∀ f w, mark f → ¬V f w)
    (f : F) (w : W) (h : mark f ∨ oldNO f) : ¬V f w := by
  rcases h with hm | hn
  · exact safeMark f w hm
  · exact safeOld f w hn

theorem alias_mark_safe {F W : Type}
    (E : F → F → Prop) (V : F → W → Prop)
    (proj : F → F → W → W)
    (sound : ∀ g f w, E g f → V g w → V f (proj g f w))
    (f : F) (negative : ∀ w, ¬V f w)
    (g : F) (hg : E g f) : ∀ w, ¬V g w :=
  fun w hw => negative _ (sound g f w hg hw)

theorem terminal_prefix_contradiction {R W : Type}
    (Prefix : Prop) (YES : R → Prop) (V : W → Prop) (Q : R → W → Prop)
    (winner : ∀ z w, Prefix → ¬Q z w)
    (assemble : ∀ z w, YES z → V w → Q z w)
    (hpref : Prefix) (z : R) (hy : YES z) : ∀ w, ¬V w :=
  fun w hv => winner z w hpref (assemble z w hy hv)

theorem finite_injury_prefix (r : Nat) (p : Nat → Nat)
    (hstep : ∀ i, i < r → p i < r → p (i+1) ≥ p i + 1)
    (hmono : ∀ i, i < r → p (i+1) ≥ p i) : p r ≥ r := by
  have h : ∀ i, i ≤ r → p i ≥ i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have hi' : i ≤ r := by omega
      have hlt : i < r := by omega
      have hb := ih hi'
      by_cases hp : p i < r
      · have hs := hstep i hlt hp
        omega
      · have hm := hmono i hlt
        omega
  exact h r (Nat.le_refl _)

#print axioms wrapper_old_no_preserved
#print axioms wrapper_old_witness_yes
#print axioms wrapper_no_safe
#print axioms alias_mark_safe
#print axioms terminal_prefix_contradiction
#print axioms finite_injury_prefix
