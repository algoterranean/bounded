import Std

theorem checked_answer_exclusive (Sat pos neg : Prop)
    (hp : pos → Sat) (hn : neg → ¬ Sat) : ¬ (pos ∧ neg) :=
  fun h => hn h.2 (hp h.1)

theorem checked_total_decision (Sat pos neg : Prop)
    (hp : pos → Sat) (hn : neg → ¬ Sat)
    (total : pos ∨ neg) : pos ↔ Sat :=
  ⟨hp, fun hs => total.elim id (fun h => False.elim (hn h hs))⟩

theorem proof_key_omitted {W P : Type} (Valid : W → Prop)
    (Proof : P → Prop) (project : W → P)
    (liftSound : ∀ w, Valid w → Proof (project w))
    (omitted : ∀ p, ¬ Proof p) : ∀ w, ¬ Valid w :=
  fun w hw => omitted (project w) (liftSound w hw)

theorem bank_completeness_failure {W P : Type} (Bank : Prop)
    (Val : W → Prop) (Ref : P → Prop) (hb : Bank)
    (noW : ∀ w, ¬ Val w) (noP : ∀ p, ¬ Ref p) :
    ¬ ∃ w p, ¬ Bank ∨ Val w ∨ Ref p :=
  fun ⟨w,p,h⟩ => h.elim (fun h => h hb) (fun h => h.elim (noW w) (noP p))

#print axioms checked_answer_exclusive
#print axioms checked_total_decision
#print axioms proof_key_omitted
#print axioms bank_completeness_failure
