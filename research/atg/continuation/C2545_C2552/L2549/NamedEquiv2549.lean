import ClockPack2549
import NamedPower2541
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Original firstRecord contains literal 0<t, so no additional clock
-- lower-bound premise is needed when re-packing.
theorem actual_record_pos (v:Bool) (a z t q b n Z:A.α)
    (h:Eval M (terminalNums M q b n t) (terminalStrings M a z Z)
      (PaperI.TerminalFormula.firstRecord v)) : leP A (oneA A) t := by
  have hp:leP A A.zero t∧A.zero≠t:=h.2.1.1
  exact (succ_le_lt A C0 _ _).mpr ((lt_form A P _ _).mp hp)

theorem actual_power_terminal (v:Bool) (a z d:A.α)
    (h:PowerTerminal A P v a z d) : ClockedTerminalI M v a z d := by
  obtain ⟨t,q,b,n,Z,hrec,y,hpow,hbound⟩:=h
  have htwo:ATGPaperIIIV0Arith.nv M 2=twoA A:=by
    change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
    rw [zero_add A C0,add_one A C0]; rfl
  have he : clockNums M n t d=envClock A P (A.add n (twoA A)) t d := by
    funext i
    unfold clockNums envClock
    by_cases hi:i=0 <;> simp [hi,htwo]
    rfl
  have hbase:leP A (oneA A) (A.add n (twoA A)) := by
    exact le_trans A C0 _ _ _ (lt_le A _ _ (lt_self_succ A C0 _)) (add_ge_right A C0 _ _)
  obtain ⟨W,hW⟩:=(paid_clock_iff_power A P _ _ _ hbase).mpr
    ⟨actual_record_pos A P v a z t q b n Z hrec,y,hpow,hbound⟩
  rw [←he] at hW
  exact ⟨t,q,b,n,Z,W,hrec,hW⟩

theorem actual_terminal_iff_power (v:Bool) (a z d:A.α) :
    ClockedTerminalI M v a z d ↔ PowerTerminal A P v a z d :=
  ⟨actual_terminal_power A P v a z d,actual_power_terminal A P v a z d⟩

-- Exact same original historical input/code/terminal/SAT semantics, with
-- independently encoded primitive-recursive polynomial time bound.
theorem actual_named_PA_exponent_iff (ρ:A.Env) :
    feval A ρ PA_TDec ↔
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀z:A.α,z≠A.zero→
      (PowerTerminal A P true a z d ∧ OrdinarySatI M z)∨
      (PowerTerminal A P false a z d ∧ ¬OrdinarySatI M z) := by
  constructor
  · exact actual_named_PA_exponent A P ρ
  · rintro ⟨a,d,hd,ha,hD⟩
    apply (actual_named_PA_nonzero A P ρ).mpr
    refine ⟨a,d,hd,ha,?_⟩
    intro z hz
    rcases hD z hz with ⟨h,hs⟩|⟨h,hs⟩
    · exact Or.inl ⟨actual_power_terminal A P _ _ _ _ h,hs⟩
    · exact Or.inr ⟨actual_power_terminal A P _ _ _ _ h,hs⟩

#print axioms actual_record_pos
#print axioms actual_power_terminal
#print axioms actual_named_PA_exponent_iff
end ATG.PAResearch.L2549
