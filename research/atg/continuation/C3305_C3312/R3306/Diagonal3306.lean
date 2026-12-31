import Std
namespace R3306
/-- No proof reflection: a concrete proof of the named timeout statement
allows a finite syntactic derivation of its negation by delay activation. -/
theorem diagonal_nonproof {S : Type} (Pr : S → Prop) (neg : S → S)
    (phi : S) (consistent : ¬ (Pr phi ∧ Pr (neg phi)))
    (activation : Pr phi → Pr (neg phi)) : ¬ Pr phi := by
  intro h
  exact consistent ⟨h,activation h⟩

theorem proof_trigger_absent {P : Type} (valid : P → Prop)
    (xs : List P) (none : ∀ p, ¬ valid p) :
    ¬ ∃ p ∈ xs, valid p := by
  rintro ⟨p,_,hp⟩
  exact none p hp

/-- Once a particular proof is within the bounded scan, delay is selected. -/
theorem later_trigger {P : Type} (valid : P → Prop) (size : P → Nat)
    (p : P) (hp : valid p) (n : Nat) (h : size p ≤ n) :
    ∃ q, valid q ∧ size q ≤ n := ⟨p,hp,h⟩

theorem physical_delay_fault (delay cap elapsed : Nat)
    (h : cap < delay) (ht : delay ≤ elapsed) : cap < elapsed := by omega

theorem true_timeout_independent {S : Type} (Pr : S → Prop) (neg : S → S)
    (truth : S → Prop) (phi : S)
    (consistent : ¬ (Pr phi ∧ Pr (neg phi)))
    (activation : Pr phi → Pr (neg phi))
    (sound : ∀ s, Pr s → truth s)
    (true_phi : truth phi) (false_neg : truth phi → ¬ truth (neg phi)) :
    ¬ Pr phi ∧ ¬ Pr (neg phi) := by
  exact ⟨diagonal_nonproof Pr neg phi consistent activation,
    fun h => false_neg true_phi (sound _ h)⟩

#print axioms diagonal_nonproof
#print axioms proof_trigger_absent
#print axioms later_trigger
#print axioms physical_delay_fault
#print axioms true_timeout_independent
end R3306
