import ClipPower2541
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem actual_clock_power_bound (b τ d W:A.α) (hb:leP A (oneA A) b)
    (h:Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) :
    ∃ y,PowGraph A P b d y ∧ leP A τ y := by
  have hl:ClockLocalExact A P b τ d W:=(clockFormula_actual_PA A P b τ d W).mp h
  obtain ⟨a,c,hcap⟩:=extract_cap A P b τ d W hl
  exact cap_implies_pow_bound A P b τ d a c hb hl.2.2.1 hcap

-- Original native firstRecord, but with the paid bit rectangle erased
-- in favour of the true internal variable-degree power graph.
def PowerTerminal (v:Bool) (a z d:A.α) : Prop :=
  ∃t q b n:A.α,∃Z:A.α,
    Eval M (terminalNums M q b n t) (terminalStrings M a z Z) (PaperI.TerminalFormula.firstRecord v) ∧
    ∃y,PowGraph A P (A.add n (twoA A)) d y ∧ leP A t y

theorem actual_terminal_power (v:Bool) (a z d:A.α)
    (h:ClockedTerminalI M v a z d) : PowerTerminal A P v a z d := by
  obtain ⟨t,q,b,n,Z,W,hrec,hclock⟩:=h
  refine ⟨t,q,b,n,Z,hrec,?_⟩
  have htwo:ATGPaperIIIV0Arith.nv M 2=twoA A:=by
    change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
    rw [zero_add A C0,add_one A C0]; rfl
  have he : clockNums M n t d=envClock A P (A.add n (twoA A)) t d := by
    funext i
    unfold clockNums envClock
    by_cases hi:i=0 <;> simp [hi,htwo]
    rfl
  rw [he] at hclock
  have hbase:leP A (oneA A) (A.add n (twoA A)) := by
    exact le_trans A C0 _ _ _ (lt_le A _ _ (lt_self_succ A C0 _)) (add_ge_right A C0 _ _)
  exact actual_clock_power_bound A P _ _ _ _ hbase hclock

theorem actual_named_PA_exponent (ρ:A.Env) (h:feval A ρ PA_TDec) :
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀z:A.α,z≠A.zero→
      (PowerTerminal A P true a z d ∧ OrdinarySatI M z)∨
      (PowerTerminal A P false a z d ∧ ¬OrdinarySatI M z) := by
  obtain ⟨a,d,hd,ha,hD⟩:=(actual_named_PA_nonzero A P ρ).mp h
  refine ⟨a,d,hd,ha,?_⟩
  intro z hz
  rcases hD z hz with ⟨h,hs⟩|⟨h,hs⟩
  · exact Or.inl ⟨actual_terminal_power A P _ _ _ _ h,hs⟩
  · exact Or.inr ⟨actual_terminal_power A P _ _ _ _ h,hs⟩

#print axioms actual_clock_power_bound
#print axioms actual_terminal_power
#print axioms actual_named_PA_exponent
end ATG.PAResearch.L2541
