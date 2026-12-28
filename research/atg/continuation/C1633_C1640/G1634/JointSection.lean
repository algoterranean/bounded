import Lean
namespace G1634

theorem coherent_reply {B R : Type} (reply : B → R) {b c : B}
    (h : b = c) : reply b = reply c := congrArg reply h

theorem missing_signed_cell {I Cell : Type} (actualCell : I → Cell)
    (stored : Cell → Prop) (pass : Prop)
    (glue : (∀ i, stored (actualCell i)) → pass)
    (fails : ¬ pass) : ¬ (∀ i, stored (actualCell i)) :=
  fun h => fails (glue h)

theorem strict_count_lower (c : Nat → Nat) (m : Nat)
    (step : ∀ k, k < m → c k + 1 ≤ c (k+1)) :
    ∀ k, k ≤ m → c 0 + k ≤ c k := by
  intro k
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    have hlt : k < m := by omega
    have prev := ih (by omega)
    have next := step k hlt
    omega

theorem not_all_fail (c : Nat → Nat) (M : Nat)
    (bound : c (M+1) ≤ M)
    (step : ∀ k, k < M+1 → c k + 1 ≤ c (k+1)) : False := by
  have h := strict_count_lower c (M+1) step (M+1) (by omega)
  omega

theorem section_refuted {A C : Type} (va : A → Prop) (vc : C → Prop)
    (sectionMap : A → C) (sectionOk : ∀ a, va a → vc (sectionMap a))
    (refute : ∀ c, ¬ vc c) : ∀ a, ¬ va a :=
  fun a ha => refute (sectionMap a) (sectionOk a ha)

#print axioms coherent_reply
#print axioms missing_signed_cell
#print axioms strict_count_lower
#print axioms not_all_fail
#print axioms section_refuted
end G1634
