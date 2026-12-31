import NativeERSound2537
namespace A3318
open NativeERSound2537

/-- Any concrete subset proof whose literal original target axioms are
    satisfied by the near-CP lift of a source-core valuation forces that
    source core to be unsatisfiable. Actual decoded ER refutation soundness. -/
theorem checked_core_unsat {X : Type} (sat : X → Nat → Prop)
    (used : List Nat) {s s' : State} {rs : List Record} {i : Nat}
    (hr : run s rs=some s') (hb : DBBound s.1 s.2) (he : s'.2[i]?=some [])
    (lift : ∀ x, (∀ j∈used, sat x j) → ∃ v,Satisfies v s.2) :
    ¬ ∃ x, ∀ j∈used, sat x j := by
  intro h
  obtain ⟨x,hx⟩:=h
  exact refutation_sound hr hb he (lift x hx)

/-- Every singly-critical source clause necessarily occurs among the
    owners used by an unsatisfiable core. -/
theorem each_critical_owner {X : Type} (sat : X → Nat → Prop)
    (all used : List Nat) (subset : ∀ j∈used, j∈all)
    (critical : ∀ i∈all, ∃ x, ∀ j∈all, j≠i → sat x j)
    (unsat : ¬ ∃ x, ∀ j∈used, sat x j) :
    ∀ i∈all, i∈used := by
  intro i hi
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hx⟩:=critical i hi
  apply unsat
  refine ⟨x, ?_⟩
  intro j hj
  exact hx j (subset j hj) (fun e=>hn (e ▸ hj))

/-- Disjoint independent local width-one layers: if their used cores
    cannot be satisfied simultaneously, some individual layer is UNSAT.
    No algorithm selecting that layer is asserted. -/
theorem one_bad_layer {L X : Type} (sat : X → L → Prop)
    (h : ¬ ∃ f : L → X, ∀ l, sat (f l) l) :
    ∃ l, ¬ ∃ x, sat x l := by
  classical
  apply Classical.byContradiction
  intro hn
  have hs : ∀ l, ∃ x, sat x l := by
    intro l
    apply Classical.byContradiction
    intro hu
    exact hn ⟨l,hu⟩
  exact h ⟨fun l=>Classical.choose (hs l), fun l=>Classical.choose_spec (hs l)⟩

#print axioms checked_core_unsat
#print axioms each_critical_owner
#print axioms one_bad_layer
end A3318
