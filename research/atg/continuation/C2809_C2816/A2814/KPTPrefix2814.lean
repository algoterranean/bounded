import PaperII
namespace ATG.PaperII.KPTPrefix2814

/-- At a fixed input length, a KPT query can depend only on earlier
challenge coordinates, and its current challenge. -/
def PrefixWin {Z : Type} (q : Nat → (Nat→Z) → Prop) (k : Nat) : Prop :=
  ∀ h : Nat→Z, ∃ i<k, q i h

/-- The exact selected circuit in the first tautological prefix, obtained
by fixing a falsifying history for its predecessor. -/
theorem prefix_specialize {Z : Type} (q : Nat→(Nat→Z)→Prop)
    (causal : ∀ i h h', (∀ j≤i,h j=h' j)→(q i h↔q i h'))
    (k : Nat) (hwin : PrefixWin q (k+1))
    (hfail : ∃ h,∀ i<k,¬q i h) :
    ∃ h : Nat→Z, ∀ z : Z, q k (fun i=>if i=k then z else h i) := by
  obtain ⟨h,hh⟩ := hfail
  refine ⟨h,?_⟩
  intro z
  let h' : Nat→Z := fun i=>if i=k then z else h i
  obtain ⟨i,hi,hq⟩ := hwin h'
  have he : i=k := by
    by_cases hn : i=k
    · exact hn
    · exfalso
      have hlt : i<k := by omega
      have hsame : ∀ j≤i,h' j=h j := by
        intro j hj
        have hjk : j≠k := by omega
        simp [h',hjk]
      exact hh i hlt ((causal i h' h hsame).mp hq)
  subst i
  exact hq

/-- A compressed diagonal KPT source (all current challenges identical) can
be enumerated without the submitted satisfying assignment. -/
theorem diagonal_select {S : Type} (g : Word→S→Word)
    (C : Word→Word→S) (pool : Word→List S)
    (covers : ∀ F a,C F a∈pool F)
    (win : ∀ F a, RawParser.verify F a=true →
      RawParser.verify F (g F (C F a))=true) :
    ∀ F a, RawParser.verify F a=true →
      ∃ w, ((pool F).map (g F)).find? (RawParser.verify F)=some w ∧
        RawParser.verify F w=true := by
  intro F a h
  let ws := (pool F).map (g F)
  cases hh : ws.find? (RawParser.verify F) with
  | some w => exact ⟨w,rfl,List.find?_some hh⟩
  | none =>
    have hbad : ∀ w∈ws,RawParser.verify F w=false :=
      by simpa [List.find?_eq_none] using hh
    have hm : g F (C F a)∈ws :=
      List.mem_map.mpr ⟨_,covers F a,rfl⟩
    have hv := win F a h
    rw [hbad _ hm] at hv
    contradiction

/-- The same diagonal proof on any finite short-summary decoder. If F has no
valid assignment, every decoder branch verifies false, not merely the one
actual branch selected by a submitted witness. -/
theorem all_decoded_invalid {S : Type} (F : Word) (g : S→Word)
    (unsat : ∀ w,RawParser.verify F w=false) :
    ∀ s,RawParser.verify F (g s)=false := fun s=>unsat (g s)

/-- If every reached advice candidate fails on a fixed F, the diagonal KPT
winning disjunction gives the original negative verification. -/
theorem diagonal_negative {S : Type} (F : Word) (g : S→Word)
    (candidate : Word→S)
    (win : ∀ a,RawParser.verify F a=true →
      RawParser.verify F (g (candidate a))=true)
    (bad : ∀ s,RawParser.verify F (g s)=false) :
    ∀ a,RawParser.verify F a=false := by
  intro a
  cases h : RawParser.verify F a
  · rfl
  · have hv := win a h
    rw [bad] at hv
    contradiction

#print axioms prefix_specialize
#print axioms diagonal_select
#print axioms all_decoded_invalid
#print axioms diagonal_negative
end ATG.PaperII.KPTPrefix2814
