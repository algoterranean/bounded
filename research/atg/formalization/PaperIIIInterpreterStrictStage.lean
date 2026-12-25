import PaperIIIInterpreterStageOrder
import PaperIIIInterpreterFamilyEquivalence
import GuardedCrossSemanticOrder

namespace ATGPaperIIIInterpreterStrictStage
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATG.GuardedResourcePrograms
open ATGPaperIIIModTheory ATGPaperIIINativeOnly ATGPaperIIIModNative
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule ATGPaperIIINativeFixedFamilyReverse
open ATG.NonstandardArithmetic ATG.NonstandardStrings
open PaperI.Native Filter
noncomputable section

/-- A genuine whole-model counterexample separating two proper rational
    stages of the one original interpreter. The larger-stage obstruction
    is an actual opposite-prime modular native scan. -/
theorem B_stage_strict_proper (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hab : a*e<b*d) (hb : b<e) :
    ∃ G : GuardedSeed,Satisfies (hull G) (interpreterStage a d) ∧
      ¬Satisfies (hull G) (interpreterStage b e) := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ := augmented_omission_seed p q hpq ha hd he hab hb
  have hq := (Fact.out : q.Prime).pos
  have hbp : 0 < b := by
    by_contra! h
    have h0 : b=0 := by omega
    rw [h0,zero_mul] at hab
    omega
  let HV := actual_satisfies_V0 G
  have hFixed : ∀ E C,parseMarked .search E=some C→
      ∀ n : NEnv (hull G),∀ s : SEnv (hull G),Holds (hull G) n s (fixedPrefixGrant a d E C) :=
    fun E C hC=>hsource _ (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hC,rfl⟩))))
  have HB := fixed_family_implies_B (hull G) HV a d ha hFixed
  refine ⟨G,?_,?_⟩
  · intro z hz n s
    rcases hz with hv|rfl
    · exact HV _ hv n s
    · exact HB n s
  · intro hBig
    have hFamily:=B_stage_entails_fixed_family (hull G) b e hbp hBig
    have hF := hFamily _ (Or.inr ⟨markedCode q,modCode q,modCode_valid q hq,rfl⟩)
    have hGr := actual_fixed_to_guarded (hull G) HV q b e hq hbp hF
    have homit := actual_omit_guardedModGrant G b e (a*e+2*b*d) (3*d*e) q hq hL hhost hguard hfail
    apply homit
    intro hg
    exact (nativeOnly_iff _ HV q hq _ _).mp (hGr _ _ hg)

/-- Strict lower and upper whole-model placement for each proper rational
    B stage, without optional universal true bounded facts in that stage. -/
theorem B_stage_proper_interval (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d : Nat} (ha : 0 < a) (had : a<d) :
    (∀ M : Model.{0,0},Satisfies M TV0Axiom→Satisfies M (interpreterStage a d)) ∧
    (∀ M : Model.{0,0},Satisfies M (interpreterStage a d)→Satisfies M V0.Axiom) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) V0.Axiom ∧ ¬Satisfies (hull G) (interpreterStage a d)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (interpreterStage a d) ∧ ¬Satisfies (hull G) TV0Axiom) := by
  have hd : 0<d := by omega
  refine ⟨fun M h=>TV0_models_interpreterStage M h a d,fun M h z hz=>h z (Or.inl hz),?_,?_⟩
  · have hcross : a*d<a*(2*d) := by
      have h : 0<a*d := Nat.mul_pos ha hd
      rw [Nat.mul_comm 2 d,←Nat.mul_assoc]
      omega
    obtain ⟨G,Hslow,Hfast⟩:=B_stage_strict_proper p q hpq ha (by omega) hd hcross had
    exact ⟨G,fun z hz=>Hslow z (Or.inl hz),Hfast⟩
  · have hcross : a*(2*d)<(a+d)*d := by
      have h := Nat.mul_lt_mul_of_pos_right had hd
      rw [Nat.mul_comm 2 d,←Nat.mul_assoc,Nat.add_mul]
      omega
    obtain ⟨G,Hslow,Hfast⟩:=B_stage_strict_proper p q hpq ha hd (by omega) hcross (by omega)
    exact ⟨G,Hslow,fun h=>Hfast (TV0_models_interpreterStage (hull G) h (a+d) (2*d))⟩

/-- A rational mediant between any two proper stages yields a third
    actual strictly intermediate one-interpreter theory, with both
    strictness countermodels explicitly supplied. -/
theorem B_stage_dense (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hab : a*e<b*d) (hb : b<e) :
    (∀ M : Model.{0,0},Satisfies M (interpreterStage b e)→Satisfies M (interpreterStage (a+b) (d+e))) ∧
    (∀ M : Model.{0,0},Satisfies M (interpreterStage (a+b) (d+e))→Satisfies M (interpreterStage a d)) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (interpreterStage a d) ∧
      ¬Satisfies (hull G) (interpreterStage (a+b) (d+e))) ∧
    (∃ G : GuardedSeed,Satisfies (hull G) (interpreterStage (a+b) (d+e)) ∧
      ¬Satisfies (hull G) (interpreterStage b e)) := by
  have hab' : a<d := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right e h
    have h2 := Nat.mul_lt_mul_of_pos_right hb hd
    rw [Nat.mul_comm e d] at h2
    omega
  have h1 : a*(d+e)<(a+b)*d := by
    rw [Nat.mul_add,Nat.add_mul];omega
  have h2 : (a+b)*e<b*(d+e) := by
    rw [Nat.add_mul,Nat.mul_add];omega
  have h3 : a+b<d+e := by omega
  exact ⟨fun M H=>ATGPaperIIIInterpreterStageOrder.B_stage_order M _ _ _ _ (by omega) h2.le H,
    fun M H=>ATGPaperIIIInterpreterStageOrder.B_stage_order M _ _ _ _ hd h1.le H,
    B_stage_strict_proper p q hpq ha hd (by omega) h1 h3,
    B_stage_strict_proper p q hpq (by omega) (by omega) he h2 hb⟩

end
end ATGPaperIIIInterpreterStrictStage
#print axioms ATGPaperIIIInterpreterStrictStage.B_stage_strict_proper
#print axioms ATGPaperIIIInterpreterStrictStage.B_stage_proper_interval
#print axioms ATGPaperIIIInterpreterStrictStage.B_stage_dense
