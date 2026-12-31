import FullDecision3637
import PaidFiber3598
import OrdinaryDecision2438
namespace R3645
open R3637 R3629 G3510 G3494 G3478 ATG.C2438 ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms
open ATG.BinaryPVOpenInduction ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 PNP.Complexity
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- The actual deterministic tuple-machine compiler, rather than an
assumption that all standard FP functions are aliases in the intrinsic language. -/
theorem tuple_open_formed {n : Nat} (V : Args n → Prop)
    (hp : inP (tupleLang V)) :
    ∃ R : OpenFormula n, ∀ x : Args n, standardEval x R ↔ V x := by
  obtain ⟨c,hc⟩ := tuple_P_formed V hp
  refine ⟨.eq (.app c (fun i => .var i)) one,?_⟩
  intro x
  change evalCode c x = 1 ↔ V x
  exact (hc x).2

/-- An actual supplied unary Boolean guard code, conjoined with the
existing historical literal Val tester, in environment [a,F]. -/
def guardedVal3645 (c : Code 1) : OpenFormula 2 :=
  .and (.eq (.app c ![.var 1]) one) valAtom3598

theorem guardedVal_standard3645 (c : Code 1) (F a : Nat) :
    standardEval ![a,F] (guardedVal3645 c) ↔
      (evalCode c ![F]=1 ∧ actualVal stdCanonical (stdStr F) (stdStr a)) := by
  change (evalCode c (fun i => evalTerm (![.var 1] i) ![a,F]) = 1 ∧
    standardEval ![a,F] valAtom3598) ↔ _
  have he : (fun i : Fin 1 => evalTerm (![.var 1] i) ![a,F]) = ![F] := by
    funext i; fin_cases i <;> rfl
  rw [he,valAtom_standard3598]

/-- A fixed standard polynomial guard, such as the delayed-diagonal
length guard, therefore has an actual full-decision formula with
exact guarded historical Val. No serialization of that guard machine
is pretended here: hp is the ordinary P theorem for its tuple language. -/
theorem guardedVal_formed3645 (G : Nat → Prop)
    (hp : inP (tupleLang (fun x : Args 1 => G (x 0)))) :
    ∃ R : OpenFormula 2, ∀ F a : Nat,
      standardEval ![a,F] R ↔ G F ∧ actualVal stdCanonical (stdStr F) (stdStr a) := by
  obtain ⟨c,hc⟩ := tuple_P_formed _ hp
  refine ⟨guardedVal3645 c,?_⟩
  intro F a
  rw [guardedVal_standard3645,(hc ![F]).2]
  rfl

theorem actual_pair_formed3645 (V0 V1 : Args 2 → Prop)
    (h0 : inP (tupleLang V0)) (h1 : inP (tupleLang V1)) :
    ∃ R0 R1 : OpenFormula 2, (∀ x, standardEval x R0 ↔ V0 x) ∧
      (∀ x, standardEval x R1 ↔ V1 x) := by
  obtain ⟨R0,hr0⟩ := tuple_open_formed V0 h0
  obtain ⟨R1,hr1⟩ := tuple_open_formed V1 h1
  exact ⟨R0,R1,hr0,hr1⟩

#print axioms tuple_open_formed
#print axioms guardedVal_standard3645
#print axioms guardedVal_formed3645
#print axioms actual_pair_formed3645
end
end R3645
