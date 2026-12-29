import GuardedBRCP2449
import PaperIIForwardStages2442

/-! Finite guarded success neighborhoods and ordinary unary P coverage.
No semantic assumption that a valid negative row is ambient UNSAT. -/
namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2449
open BatchRuntime2443 (nativeChecker concretePack sourceSeed)
open PCMEnum (Routine)
open PCMKernelClosure (BRep)
open PCMRecordCompose (allChecks allChecks_rep allChecks_exact)
open ATG.PaperII.ForwardStages2442 (bool_rep_inP)
open PNP.Complexity PaperI.Native

def unaryP (S : Nat → Prop) : Prop :=
  ∃ p : Word → Prop, inP p ∧ ∀ m, p (List.replicate m true) ↔ S m

def fixedSuccess (r : Routine) (ij : Nat × Nat) (m : Nat) : Bool :=
  checkPack (nativeChecker r) m (legalGenerator ij.1 m) (concretePack ij.2 m)

theorem fixedSuccess_exact (r : Routine) (ij : Nat × Nat) (m : Nat) :
    fixedSuccess r ij m = true ↔
    ValidPack (nativeChecker r) m (legalGenerator ij.1 m) (concretePack ij.2 m) :=
  checkPack_exact _ _ _ _

/-- Actual native checker interface: each fixed pair must be compiled,
not just given a polynomial output bound or a logical decidability proof. -/
def FixedPairCompiler (r : Routine) : Prop :=
  ∀ ij : Nat × Nat, ∃ f : Word → Bool, BRep f ∧
    ∀ m, f (List.replicate m true) = fixedSuccess r ij m

theorem finiteRegion_rep (r : Routine) (hc : FixedPairCompiler r) (ps : List (Nat × Nat)) :
    ∃ f : Word → Bool, BRep f ∧
      ∀ m, f (List.replicate m true)=true ↔ finiteRegion r ps m := by
  induction ps with
  | nil =>
    refine ⟨allChecks [],allChecks_rep [] (by simp),?_⟩
    intro m
    simp [allChecks,finiteRegion]
  | cons ij ps ih =>
    obtain ⟨f,hf,he⟩:=hc ij
    obtain ⟨g,hg,hh⟩:=ih
    refine ⟨fun w=>g w && f w,PCMConjunctionFull.conjunction _ _ hg hf,?_⟩
    intro m
    rw [Bool.and_eq_true,hh,he,fixedSuccess_exact,finiteRegion_cons]

theorem feasible_unaryP (r : Routine) (hc : FixedPairCompiler r) (S : Nat → Prop)
    (hs : feasible r S) : unaryP S := by
  obtain ⟨ps,hps⟩:=hs
  obtain ⟨f,hf,he⟩:=finiteRegion_rep r hc ps
  exact ⟨fun w=>f w=true,bool_rep_inP hf,fun m=>(he m).trans (hps m).symm⟩

theorem manuscript_to_guarded (r : Routine) (hc : FixedPairCompiler r)
    (br : BRCP (nativeChecker r) legalGenerator concretePack unaryP) :
    BRCP (nativeChecker r) legalGenerator concretePack (feasible r) := by
  intro i S hS hInf
  exact br i S (feasible_unaryP r hc S hS) hInf

theorem manuscript_coverage (r : Routine) (hc : FixedPairCompiler r)
    (br : BRCP (nativeChecker r) legalGenerator concretePack unaryP) :
    ∃ U : Ultrafilter Nat,
      BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ i, ∃ j, (PCMFiniteModel.asLarge U).mem
        (fun m=>ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m)) :=
  guarded_ultrafilter r (manuscript_to_guarded r hc br)

#print axioms fixedSuccess_exact
#print axioms finiteRegion_rep
#print axioms feasible_unaryP
#print axioms manuscript_to_guarded
#print axioms manuscript_coverage
end ATG.PaperII.BatchRegion2460
