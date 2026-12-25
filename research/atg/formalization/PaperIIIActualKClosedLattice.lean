import PaperIIIActualKProfileCounts
import GuardedCompactClauses

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.PaperIIICatalan ATGPaperIII ATGPaperIII.Intervals ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
noncomputable section

theorem closedSeed_models_iff_actual (M:Model) (T:Theory) :
    Satisfies M (closedSeed T) ↔ Satisfies M T := by
  constructor
  · intro H z hz n s
    exact universalClose_elim M z n n s s (H _ ⟨z,hz,rfl⟩ n s)
  · intro H z hz
    obtain ⟨w,hw,rfl⟩:=hz
    exact close_from_all M w (H w hw)

theorem closedSeed_provable_actual (T:Theory) (z:FullFormula) :
    Provable (closedSeed T) z ↔ Provable T z :=
  actual_theory_equivalence (fun M=>closedSeed_models_iff_actual M T) z

def KClosed (p:Nat) (s t:ℝ) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable (actualKCut p s t) z

theorem KClosed_deductive (p:Nat) (s t:ℝ) : ClosedDeductive (KClosed p s t) := by
  refine ⟨fun z hz=>(closed_iff_shiftStable z).mp hz.1,?_⟩
  intro z hz H
  exact ⟨(closed_iff_shiftStable z).mpr hz,derives_replace (fun _ h=>h.2) H⟩

theorem KAtom_closed (p:Nat) (z:KAtom) : fullScoped 0 0 (KAtom.formula p z) := by
  rcases z with ⟨b,w⟩
  cases b <;> exact universalClose_closed _

theorem KClosed_clause (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u:KPoint) (L:List KAtom) :
    KClosed p u.s u.t (disjunction (L.map (KAtom.formula p))) ↔ ∃ z∈L,u.admitted z := by
  have hs : fullScoped 0 0 (disjunction (L.map (KAtom.formula p))) := by
    apply (closed_iff_shiftStable _).mpr
    apply disjunction_stable
    intro z hz
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    exact (closed_iff_shiftStable _).mp (KAtom_closed p a)
  unfold KClosed
  rw [and_iff_right hs]
  exact actualK_clause_exact p q hpq u L

theorem KClosed_models (M:Model) (p:Nat) (s t:ℝ) :
    Satisfies M (KClosed p s t) ↔ Satisfies M (actualKCut p s t) := by
  constructor
  · intro H
    apply (closedSeed_models_iff_actual M _).mp
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    exact H _ ⟨universalClose_closed _, universalClose_provable _ (.axiomOf hw)⟩
  · intro H z hz n ss
    exact theorem_sound hz.2 M H n ss

theorem KClosed_join_actual (p:Nat) (u v:KPoint) :
    StableJoin (KClosed p u.s u.t) (KClosed p v.s v.t)=KClosed p (u.join v).s (u.join v).t := by
  funext z
  apply propext
  change (ShiftStable z ∧ Provable (fun f=>KClosed p u.s u.t f ∨ KClosed p v.s v.t f) z) ↔ _
  rw [← closed_iff_shiftStable]
  unfold KClosed
  simp only [and_congr_right_iff]
  intro _
  rw [← actualK_deductive_join p u v z]
  apply actual_theory_equivalence
  intro M
  constructor
  · intro H f hf
    rcases hf with hf|hf
    · have HM : Satisfies M (actualKCut p u.s u.t) :=
        (KClosed_models M p u.s u.t).mp (fun w hw=>H w (Or.inl hw))
      exact theorem_sound hf M HM
    · have HM : Satisfies M (actualKCut p v.s v.t) :=
        (KClosed_models M p v.s v.t).mp (fun w hw=>H w (Or.inr hw))
      exact theorem_sound hf M HM
  · intro H f hf
    exact H f (hf.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2))

def actualKClosedGrid (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    PointTheory Interval KAtom FullFormula where
  le := Below
  refl _ := ⟨le_rfl,le_rfl⟩
  trans := fun {u v w}=>below_trans u v w
  T u := KClosed p (gridLeft u) (gridRight u)
  monotone := by
    intro u v h z hz
    have hh:=(interval_grid_order u v).mp h
    exact ⟨hz.1,derives_mono (K_ax_mono p hh.1 hh.2) hz.2⟩
  atom u z := (KGridPoint u).admitted z
  clause L := disjunction (L.map (KAtom.formula p))
  clauseExact u L _ := KClosed_clause p q hpq (KGridPoint u) L
  separates u v h := KPoint.separates (KGridPoint u) (KGridPoint v)
    (fun hh=>h ((interval_grid_order u v).mpr hh))

theorem KClosedGrid_join (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (u v:Interval) :
    StableJoin ((actualKClosedGrid p q hpq).T u) ((actualKClosedGrid p q hpq).T v)=
      (actualKClosedGrid p q hpq).T (join u v) := by
  change StableJoin (KClosed p (gridLeft u) (gridRight u)) (KClosed p (gridLeft v) (gridRight v))=
    KClosed p (gridLeft (join u v)) (gridRight (join u v))
  rw [grid_left_join,grid_right_join]
  exact KClosed_join_actual p (KGridPoint u) (KGridPoint v)

def KClosedGridExprSet (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (n:Nat) : Set Theory :=
    Set.range (ATG.PaperIIICatalan.eval (actualKClosedGrid p q hpq) StableJoin (n:=n))

noncomputable def KClosedGridFintype (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (n:Nat) :
    Fintype (KClosedGridExprSet p q hpq n) :=
  literalFintype (actualKClosedGrid p q hpq) (fun _ _=>Iff.rfl)
    (fun u=>KClosed_deductive p (gridLeft u) (gridRight u)) (KClosedGrid_join p q hpq) n

theorem actual_K_grid_Catalan (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (n:Nat) :
    @Fintype.card _ (KClosedGridFintype p q hpq n)=catalan (n+1)-1 :=
  literal_generated_Catalan (actualKClosedGrid p q hpq) (fun _ _=>Iff.rfl)
    (fun u=>KClosed_deductive p (gridLeft u) (gridRight u)) (KClosedGrid_join p q hpq) n

theorem actual_K_grid_normal_forms (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (n:Nat) :
    KClosedGridExprSet p q hpq n=characterizedMeets (actualKClosedGrid p q hpq) n :=
  range_eval_eq_characterizedMeets (actualKClosedGrid p q hpq) StableJoin (fun _ _=>Iff.rfl)
    (literal_finite_join_common (actualKClosedGrid p q hpq)
      (fun u=>KClosed_deductive p (gridLeft u) (gridRight u)) (KClosedGrid_join p q hpq)) n

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.closedSeed_models_iff_actual
#print axioms ATGPaperIIIActualMixedCut.closedSeed_provable_actual
#print axioms ATGPaperIIIActualMixedCut.KClosed_deductive
#print axioms ATGPaperIIIActualMixedCut.KAtom_closed
#print axioms ATGPaperIIIActualMixedCut.KClosed_clause
#print axioms ATGPaperIIIActualMixedCut.KClosed_models
#print axioms ATGPaperIIIActualMixedCut.KClosed_join_actual
#print axioms ATGPaperIIIActualMixedCut.KClosedGrid_join
#print axioms ATGPaperIIIActualMixedCut.actual_K_grid_Catalan
#print axioms ATGPaperIIIActualMixedCut.actual_K_grid_normal_forms
