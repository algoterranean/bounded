import Std
namespace Z2563

/-- Bounded existential reflection and cofinal majorants bar new hard pairs.
The relative arithmetic interpretation of reflection is external. -/
theorem noPairExtension {I O : Type}
    (pairI : I → Prop) (pairO : O → Prop)
    (majorant : O → I) (reflected : ∀ o, pairO o → pairI (majorant o))
    (noPair : ∀ i, ¬pairI i) :
    ∀ o, ¬pairO o := by
  intro o h
  exact noPair (majorant o) (reflected o h)

theorem tailFromComplete {F : Type}
    (tail taut short pair : F → Prop)
    (efCompletion : ∀ f, taut f → ¬short f → pair f)
    (noPair : ∀ f, tail f → ¬pair f) :
    ∀ f, tail f → taut f → short f := by
  classical
  intro f ht htaut
  by_cases hs : short f
  · exact hs
  · exact False.elim (noPair f ht (efCompletion f htaut hs))

/-- Every row scheduled once and thereafter persistent gives full tail
coverage in the raw union, without claiming induction there. -/
theorem unionCoverage {F : Type} (present covered : Nat → F → Prop)
    (inUnion : F → Prop)
    (entry : ∀ f, inUnion f → ∃ n, present n f)
    (schedule : ∀ n f, present n f → ∃ k, n≤k ∧ covered k f) :
    ∀ f, inUnion f → ∃ k, covered k f := by
  intro f hf
  obtain ⟨n,hn⟩ := entry f hf
  obtain ⟨k,_,hk⟩ := schedule n f hn
  exact ⟨k,hk⟩

/-- Counterexamples to universal bounded sentences are preserved by old
parameter embeddings reflecting their bounded matrix. -/
theorem universalConservativity {M N : Type} (emb : M → N)
    (A : M → Prop) (B : N → Prop)
    (reflect : ∀ m, B (emb m) → A m)
    (holdsN : ∀ n, B n) :
    ∀ m, A m := by
  intro m
  exact reflect m (holdsN (emb m))

/-- Local negative certificate, unlike mere semantic negation, persists
with open soundness through completion. -/
theorem stableMixed {P C Neg : Nat → Prop}
    (pos : Nat) (hpos : P pos) (hcert : C (pos+1))
    (sound : ∀ i, C i → Neg i) :
    P pos ∧ Neg (pos+1) :=
  ⟨hpos,sound _ hcert⟩

/-- A schematic example of why preservation of old existential-open truth
does not supply a new negative witness after extending. -/
theorem negativeCanDisappear :
    ∃ (present : Nat → Nat → Prop) (A : Nat → Nat → Prop),
      (∀ i, present 0 i → (A 0 i ↔ A 1 i)) ∧
      (∃ i, present 1 i ∧ ¬present 0 i ∧ ¬A 1 i ∧ A 2 i) := by
  refine ⟨fun n i => i≤n,fun n i => i=0 ∨ n≥2, ?_, ?_⟩
  · intro i hi
    have he : i=0 := by omega
    simp [he]
  · exact ⟨1,by decide,by decide,by decide,by decide⟩

#print axioms noPairExtension
#print axioms tailFromComplete
#print axioms unionCoverage
#print axioms universalConservativity
#print axioms stableMixed
#print axioms negativeCanDisappear
end Z2563
