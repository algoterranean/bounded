import PaperIPMMStageProgress

/-! The exact local stage progress implies strict decrease in the number
of still-unknown edges, hence the r-stage invariant once the finite
maximal-selection theorem supplies the alternatives. The maximality
assertion itself is not assumed to be an already proved theorem. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def unknownCount (E C : Finset (Edge N k)) : Nat := (C\E).card

theorem unknown_decreases (E D C : Finset (Edge N k)) (e : Edge N k) (he:e∈C) (hn:e∉E) (hd:e∈D) :
    unknownCount (E∪D) C<unknownCount E C := by
  unfold unknownCount
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    have hh:=Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hh.1,fun h=>hh.2 (Finset.mem_union_left _ h)⟩
  · intro h
    have hm : e∈C\E:=Finset.mem_sdiff.mpr ⟨he,hn⟩
    rw [←h] at hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ hd)

def StageAlternative (E A C : Finset (Edge N k)) : Prop :=
  (∃ e,e∈A ∧ e∈C ∧ e∉E) ∨ (¬Consistent (E∪A∪C)) ∨
    ∃ K : Graph N k,(E∪A∪C)⊆edges K ∧
      ∃ e f,e∈A ∧ f∈C ∧ e∉E ∧ f∉E ∧ label K e=label K f ∧
        ((e.layer.val≤f.layer.val ∧ BetweenKnown K E e f) ∨ (f.layer.val≤e.layer.val ∧ BetweenKnown K E f e))

theorem stage_alternative_decreases (H G : Graph N k) (E A C : Finset (Edge N k))
    (hHA:E∪A⊆edges H) (hC:Consistent (E∪C)) (hAlt:StageAlternative E A C)
    (hCons:Consistent (E∪answers G (stageQueries H E A)∪C)) :
    unknownCount (E∪answers G (stageQueries H E A)) C<unknownCount E C := by
  rcases hAlt with ⟨e,he,hc,hn⟩|hbad|⟨K,hK,e,f,he,hf,hen,hfn,hl,hlink⟩
  · exact unknown_decreases _ _ _ e hc hn (stage_selected_progress H G E A C (fun x hx=>hHA (Finset.mem_union_right _ hx)) e he hc hn hCons)
  · obtain ⟨f,hf,hfn,hans⟩:=stage_conflict_progress H G E A C hHA hC hbad hCons
    exact unknown_decreases _ _ _ f hf hfn hans
  · exact unknown_decreases _ _ _ f hf hfn
      (stage_linked_progress H G K E A C (fun x hx=>hHA (Finset.mem_union_left _ hx)) hK e f he hf hen hfn hl hlink hCons)

theorem unknownCount_zero (E C : Finset (Edge N k)) : unknownCount E C=0↔C⊆E := by
  simp [unknownCount,Finset.sdiff_eq_empty_iff_subset]

theorem unknownCount_le_card (E C : Finset (Edge N k)) : unknownCount E C≤C.card :=
  Finset.card_le_card Finset.sdiff_subset

#print axioms unknown_decreases
#print axioms stage_alternative_decreases
#print axioms unknownCount_zero
#print axioms unknownCount_le_card
end
end PaperI.PMM
