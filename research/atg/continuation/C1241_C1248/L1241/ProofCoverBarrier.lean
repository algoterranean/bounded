import Std
namespace CycleL1241
def Qstar {Key Witness Record : Type}
    (guard : Key → Record → Prop)
    (valid : Key → Witness → Prop)
    (out : Record → Witness)
    (x : Key) (w : Witness) (z : Record) : Prop :=
  guard x z ∧ valid x (out z) ∧ ¬ valid x w
theorem two_round_witness {Key Witness Record : Type}
    (guard : Key → Record → Prop) (valid : Key → Witness → Prop)
    (out : Record → Witness) (x : Key) (w : Witness) (z₁ z₂ : Record) :
    ¬ Qstar guard valid out x w z₁ ∨
    ¬ Qstar guard valid out x (out z₁) z₂ := by
  by_cases h : Qstar guard valid out x w z₁
  · right
    intro h₂
    exact h₂.2.2 h.2.1
  · exact Or.inl h
theorem canonical_Qstar_iff {Key Witness Record : Type}
    (guard : Key → Record → Prop) (valid : Key → Witness → Prop)
    (out : Record → Witness) (x : Key) (w : Witness) (z : Record)
    (hg : guard x z) (hv : valid x (out z)) :
    Qstar guard valid out x w z ↔ ¬ valid x w := by
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨hg, hv, h⟩
theorem canonical_failure_gives_witness {Key Witness Record : Type}
    (guard : Key → Record → Prop) (valid : Key → Witness → Prop)
    (out : Record → Witness) (x : Key) (w : Witness) (z : Record)
    (hg : guard x z) (hv : valid x (out z))
    (failure : ¬ Qstar guard valid out x w z) : valid x w := by
  apply Classical.byContradiction
  intro h
  exact failure ⟨hg, hv, h⟩
theorem causal_cover_gives_witness {Key Witness : Type}
    (valid : Key → Witness → Prop) (x : Key) (first : Witness)
    (cover : List Witness)
    (if_first_bad_later : ¬ valid x first → ∃ w ∈ cover, valid x w) :
    ∃ w ∈ first :: cover, valid x w := by
  by_cases h : valid x first
  · exact ⟨first, by simp, h⟩
  · obtain ⟨w, hw, hv⟩ := if_first_bad_later h
    exact ⟨w, by exact List.mem_cons_of_mem _ hw, hv⟩
#print axioms two_round_witness
#print axioms canonical_Qstar_iff
#print axioms canonical_failure_gives_witness
#print axioms causal_cover_gives_witness
end CycleL1241
