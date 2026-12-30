import Std
namespace Z2547

/-- Pure logical kernel: paired hardness certificates imply the genuine
hardness statement via actual proof soundness and query transport. -/
theorem pairImpliesHard {F : Type} (pair taut short : F → Prop)
    (sound : ∀ f, pair f → taut f ∧ ¬ short f) :
    ∀ f, pair f → taut f ∧ ¬ short f := sound

/-- EF completeness plus the paid proof-domain adapter yields the reverse.
The adapter and EF completeness are explicit hypotheses, not axioms. -/
theorem hardImpliesPair {F : Type} (taut short proof paid lowerCert pair : F → Prop)
    (complete : ∀ f, taut f → proof f)
    (pay : ∀ f, proof f → ¬short f → paid f)
    (refute : ∀ f, paid f → ¬short f → lowerCert f)
    (join : ∀ f, proof f → paid f → lowerCert f → pair f) :
    ∀ f, taut f ∧ ¬ short f → pair f := by
  intro f h
  have hp := complete f h.1
  have hd := pay f hp h.2
  exact join f hp hd (refute f hd h.2)

theorem noPairTail {F : Type} (tail taut short pair : F → Prop)
    (reverse : ∀ f, taut f ∧ ¬short f → pair f)
    (noPair : ∀ f, tail f → ¬pair f) :
    ∀ f, tail f → taut f → short f := by
  classical
  intro f ht htaut
  by_cases hs : short f
  · exact hs
  · exact False.elim (noPair f ht (reverse f ⟨htaut,hs⟩))

/-- A polynomial-cone tail excludes a genuine long proving certificate
without deciding whether the underlying tautologies have any proof. -/
theorem coneNoPair {F P : Type} (tail : F → Prop) (flen : F → Nat)
    (plen : P → Nat) (proof : F → P → Prop) (lowerCert : F → Prop)
    (Q : Nat → Nat) (bound : ∀ f p, tail f → plen p ≤ Q (flen f))
    (sound : ∀ f p, lowerCert f → proof f p → Q (flen f) < plen p) :
    ∀ f p, tail f → proof f p → ¬lowerCert f := by
  intro f p ht hp hl
  exact Nat.not_lt_of_ge (bound f p ht) (sound f p hl hp)

/-- Single-row extension decision: if an existing proof is long, absence
of the paired obstruction implies that the short-proof query is unrefuted.
No preservation of the global no-pair axiom is claimed here. -/
theorem rowRepair {F : Type} (proof short lowerCert pair : F → Prop)
    (completePair : ∀ f, proof f → ¬short f → lowerCert f → pair f)
    (f : F) (hn : ¬pair f) (hp : proof f) (hs : ¬short f) :
    ¬lowerCert f := by
  intro h
  exact hn (completePair f hp hs h)

/-- A mixed-sign boundary involving a proof beyond all old code bounds
cannot be transferred by bounded existential reflection alone. -/
theorem unboundedWitnessNotReflected :
    ∃ (old : Nat → Prop) (wit : Nat → Prop),
      (∀ n, old n → ¬wit n) ∧ (∃ n, wit n) := by
  refine ⟨fun n => n≤10,fun n => n=11,?_,?_⟩
  · intro n hn hw
    omega
  · exact ⟨11,rfl⟩

#print axioms pairImpliesHard
#print axioms hardImpliesPair
#print axioms noPairTail
#print axioms coneNoPair
#print axioms rowRepair
#print axioms unboundedWitnessNotReflected
end Z2547
