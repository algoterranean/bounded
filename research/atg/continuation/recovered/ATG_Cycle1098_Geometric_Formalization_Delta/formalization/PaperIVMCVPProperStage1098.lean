import PaperIVMCVPGeometricIndependence1098
import PaperIIIInterpreterStrictStage

/-! First unconditional theory-level independence of the actual closed
source-tagged geometric totality sentence in the proper one-interpreter
stages. Uses exact previously constructed strict-stage countermodels. -/
namespace ATG.PaperIVMCVPProperStage1098
open ATG.TwoSorted FullFormula ATG.StandardV0 ATG.MonotoneTV0
open ATG.GuardedResourcePrograms ATGPaperIIIInterpreterSchedule
open ATGPaperIIIInterpreterStrictStage
open ATG.PaperIVMCVPGeometricSentence1098 ATG.PaperIVMCVPGeometricIndependence1098
noncomputable section

theorem geometric_independent_proper_stage (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d:Nat}(ha:0<a)(had:a<d):
    ¬Provable (interpreterStage a d) geometricSentence ∧
      ¬Provable (interpreterStage a d) (.not geometricSentence) :=by
  obtain ⟨_,hBase,_,G,hG,hNot⟩:=B_stage_proper_interval p q hpq ha had
  exact geometric_independent_of (interpreterStage a d)
    (TV0_models_interpreterStage stdCanonical std_satisfies_TV0 a d)
    (hull G) (hBase _ hG) hG hNot

theorem geometric_independent_all_proper_stages {a d:Nat}(ha:0<a)(had:a<d):
    ¬Provable (interpreterStage a d) geometricSentence ∧
      ¬Provable (interpreterStage a d) (.not geometricSentence) :=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  letI:Fact (Nat.Prime 3):=⟨by decide⟩
  exact geometric_independent_proper_stage 2 3 (by decide) ha had

theorem geometric_independent_V0 :
    ¬Provable V0.Axiom geometricSentence ∧ ¬Provable V0.Axiom (.not geometricSentence) :=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  letI:Fact (Nat.Prime 3):=⟨by decide⟩
  obtain ⟨_,hBase,_,G,hG,hNot⟩:=B_stage_proper_interval 2 3 (by decide) (a:=1) (d:=2) (by decide) (by decide)
  exact geometric_independent_of V0.Axiom std_satisfies_V0 (hull G) (hBase _ hG) (hBase _ hG) hNot

#print axioms geometric_independent_all_proper_stages
#print axioms geometric_independent_V0
end
end ATG.PaperIVMCVPProperStage1098
