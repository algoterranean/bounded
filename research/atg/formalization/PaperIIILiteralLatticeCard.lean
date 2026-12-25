import PaperIIIFiniteLatticeCard
import PaperIIIDeductiveLattice

namespace ATG.TwoSorted
open FullFormula

def StableJoin (A B : Theory) : Theory := fun p => ShiftStable p ∧ dedJoin A B p

theorem stableJoin_comm (A B : Theory) : StableJoin A B = StableJoin B A := by
  funext p
  apply propext
  constructor <;> rintro ⟨hs,hd⟩ <;>
    exact ⟨hs,derives_mono (fun _ h => h.elim Or.inr Or.inl) hd⟩

theorem stableJoin_closed (A B : Theory) : ClosedDeductive (StableJoin A B) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro p hp hd
  exact ⟨hp,derives_replace (fun q h => h.2) hd⟩

theorem stableMeet_closed {A B : Theory} (hA : ClosedDeductive A) (hB : ClosedDeductive B) :
    ClosedDeductive (dedMeet A B) := by
  refine ⟨fun p h => hA.1 p h.1,?_⟩
  intro p hp hd
  exact ⟨hA.2 p hp (derives_mono (fun _ h => h.1) hd),
    hB.2 p hp (derives_mono (fun _ h => h.2) hd)⟩

theorem stableJoin_distrib {A B C : Theory} (hA : ClosedDeductive A) (hB : ClosedDeductive B) :
    StableJoin (dedMeet A B) C = dedMeet (StableJoin A C) (StableJoin B C) := by
  funext p
  apply propext
  change (ShiftStable p ∧ dedJoin (dedMeet A B) C p) ↔ _
  rw [literal_deductive_distributive hA hB]
  change ShiftStable p ∧ (dedJoin A C p ∧ dedJoin B C p) ↔
    (ShiftStable p ∧ dedJoin A C p) ∧ (ShiftStable p ∧ dedJoin B C p)
  tauto

theorem stableJoin_distrib_right {A B C : Theory}
    (hB : ClosedDeductive B) (hC : ClosedDeductive C) :
    StableJoin A (dedMeet B C) = dedMeet (StableJoin A B) (StableJoin A C) := by
  rw [stableJoin_comm A,stableJoin_distrib hB hC, stableJoin_comm B,stableJoin_comm C]

end ATG.TwoSorted

namespace ATG.PaperIIICatalan
open ATGPaperIII
open ATGPaperIII.Intervals
open ATG.TwoSorted

variable {A : Type} (T : PointTheory Interval A FullFormula)

theorem common_cons_literal (u : Interval) (L : List Interval) :
    common T (listSet (u::L)) = dedMeet (T.T u) (common T (listSet L)) := by
  funext p
  apply propext
  constructor
  · intro h
    exact ⟨h u (by simp [listSet]),fun v hv => h v (List.mem_cons_of_mem _ hv)⟩
  · rintro ⟨hu,hL⟩ v hv
    rcases List.mem_cons.1 hv with rfl|hv
    · exact hu
    · exact hL v hv

theorem common_singleton_literal (u : Interval) : common T (listSet [u]) = T.T u := by
  funext p; apply propext
  constructor
  · intro h; exact h u (by simp [listSet])
  · intro h v hv
    have e : v=u := List.mem_singleton.1 hv
    subst v; exact h

theorem literal_common_closed (hcl : ∀ u, ClosedDeductive (T.T u))
    (L : List Interval) (hne : L≠[]) : ClosedDeductive (common T (listSet L)) := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons u L ih =>
    cases L with
    | nil => rw [common_singleton_literal]; exact hcl u
    | cons w ws =>
      rw [common_cons_literal]
      exact stableMeet_closed (hcl u) (ih (by simp))

theorem list_union_common (B C : List Interval) :
    dedMeet (common T (listSet B)) (common T (listSet C)) = common T (listSet (B++C)) := by
  exact (calc
    common T (listSet (B++C)) = common T (Union (listSet B) (listSet C)) := by rw [listSet_append]
    _ = Meet (common T (listSet B)) (common T (listSet C)) := common_union T _ _).symm

theorem single_join_common (hcl : ∀ u, ClosedDeductive (T.T u))
    (hpoint : ∀ u v, StableJoin (T.T u) (T.T v) = T.T (join u v))
    (u : Interval) (C : List Interval) (hC : C ≠ []) :
    StableJoin (T.T u) (common T (listSet C)) =
      common T (listSet (C.map (join u))) := by
  induction C with
  | nil => exact False.elim (hC rfl)
  | cons v C ih =>
    cases C with
    | nil => simp [common_singleton_literal,hpoint]
    | cons w ws =>
      rw [common_cons_literal,stableJoin_distrib_right (hcl v) (literal_common_closed T hcl _ (by simp))]
      rw [hpoint,ih (by simp)]
      simp [common_cons_literal]

theorem literal_finite_join_common (hcl : ∀ u, ClosedDeductive (T.T u))
    (hpoint : ∀ u v, StableJoin (T.T u) (T.T v) = T.T (join u v))
    (B C : List Interval) (hB : B≠[]) (hC : C≠[]) :
    StableJoin (common T (listSet B)) (common T (listSet C)) =
      common T (listSet (B.flatMap (fun u => C.map (join u)))) := by
  induction B with
  | nil => exact False.elim (hB rfl)
  | cons u B ih =>
    cases B with
    | nil =>
      simp only [common_singleton_literal,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact single_join_common T hcl hpoint u C hC
    | cons w ws =>
      rw [common_cons_literal,stableJoin_distrib (hcl u) (literal_common_closed T hcl _ (by simp)),
        single_join_common T hcl hpoint u C hC,ih (by simp),list_union_common]
      rfl

noncomputable def literalFintype
    (horder : ∀ u v, T.le u v ↔ Below u v)
    (hcl : ∀ u, ClosedDeductive (T.T u))
    (hpoint : ∀ u v, StableJoin (T.T u) (T.T v) = T.T (join u v)) (n : Nat) :
    Fintype (Set.range (eval T StableJoin (n:=n))) :=
  finiteGeneratedFintype T StableJoin horder (literal_finite_join_common T hcl hpoint) n

theorem literal_generated_Catalan
    (horder : ∀ u v, T.le u v ↔ Below u v)
    (hcl : ∀ u, ClosedDeductive (T.T u))
    (hpoint : ∀ u v, StableJoin (T.T u) (T.T v) = T.T (join u v)) (n : Nat) :
    @Fintype.card _ (literalFintype T horder hcl hpoint n) = catalan (n+1)-1 :=
  finite_generated_Catalan T StableJoin horder (literal_finite_join_common T hcl hpoint) n

#print axioms ATG.TwoSorted.stableJoin_distrib
#print axioms literal_finite_join_common
#print axioms literal_generated_Catalan
end ATG.PaperIIICatalan
