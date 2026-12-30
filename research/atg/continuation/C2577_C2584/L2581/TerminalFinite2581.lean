import RecordBounds2581
import NumericLength2581
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C0

-- All remaining actual native decision witnesses are numerically bounded.
-- Fixed n is the actual marked input's length minus one; T is the
-- independently encoded time bound (n+2)^d; Y bounds all trace integers.
def TerminalFinite (v:Bool) (e z d:A.α):Prop :=
  ∃n T Y:A.α,(M).length z=A.succ n∧
    PowGraph A P (A.add n (twoA A)) d T∧
    PowGraph A P (twoA A) (traceSize A P ((M).length e) ((M).length e) n T) Y∧
    ∃q b t Z:A.α,leP A q ((M).length e)∧leP A b ((M).length e)∧
      leP A t T∧ltP A Z Y∧Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)

theorem terminal_finite_exact (v:Bool) (e z d:A.α):
    NumericTerminal A P v e z d↔TerminalFinite A P v e z d := by
  rw [numeric_terminal_exact A P,actual_terminal_iff_power A P]
  constructor
  · rintro ⟨t,q,b,n,Z,hrec,T,hpow,ht⟩
    obtain ⟨hq,hb,hn,hz⟩:=actual_terminal_dimensions A P v q b n t e Z z hrec
    let U:=traceSize A P ((M).length e) ((M).length e) n T
    obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) U
    have hlen:leP A ((M).length Z) U:=by
      rw [hz]
      exact traceSize_mono A P _ _ _ _ _ _ _ _ hq hb (ATG.PAResearch.L2525.le_refl A C0 _) ht
    exact ⟨n,T,Y,hn,hpow,hY,q,b,t,Z,hq,hb,ht,
      length_numeric_bound A P _ _ _ hY hlen,(terminalCheck_exact A P _ _ _ _ _ _ _ _).mpr hrec⟩
  · rintro ⟨n,T,Y,_,hpow,_,q,b,t,Z,_,_,ht,_,hcheck⟩
    exact ⟨t,q,b,n,Z,(terminalCheck_exact A P _ _ _ _ _ _ _ _).mp hcheck,T,hpow,ht⟩

theorem numeric_terminal_invalid_input (v:Bool) (e z d:A.α) (hz:z=A.zero): ¬NumericTerminal A P v e z d := by
  intro h
  obtain ⟨n,T,Y,hzn,_,_,_⟩:=(terminal_finite_exact A P _ _ _ _).mp h
  subst z
  have hlen:(M).length A.zero=A.zero:=
    ((actualWordGraphs E (expanded_base A C0) (expanded_beta A C0) (expanded_induction A C0) (expanded_half A C0)
      (expanded_length_laws A C0)).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
  rw [hlen] at hzn
  exact (C0).noZero n hzn.symm

theorem numeric_terminal_implies_valid (v:Bool) (e z d:A.α) (h:NumericTerminal A P v e z d):
    NumericValid A P e := by
  obtain ⟨t,q,b,n,Z,W,hrec,_⟩:=(numeric_terminal_exact A P _ _ _ _).mp h
  apply (numeric_valid_exact A P _).mpr
  refine ⟨q,b,Z,?_⟩
  apply (formula_local (PaperI.RankFormula.staticFormula .decision)
      (PaperI.RankFormula.staticFormula_scoped .decision)
      (n:=terminalNums M q b n t) (n':=fun i=>if i=0 then q else b)
      (s:=terminalStrings M e z Z) (s':=fun i=>if i=0 then e else Z) ?_ ?_).mp hrec.1.1
  · intro i hi;rcases i with _|_|i <;> first | rfl | omega
  · intro i hi;rcases i with _|_|i <;> first | rfl | omega

-- A decider total on every actual marked input automatically supplies a
-- static code witness. Thus no extra unbounded static rank search is
-- needed in the universal no-Bad formulation.
theorem numericD_no_separate_valid :
    NumericD A P ↔ ∃e d:A.α,leP A (oneA A) d∧∀z,¬NumericBad A P e d z := by
  unfold NumericD
  constructor
  · rintro ⟨e,d,hd,_,h⟩;exact ⟨e,d,hd,h⟩
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_,h⟩
    have hz:Check A P markCheckD (fun _=>oneA A) := by
      rw [markCheck_exact A P,actual_marker_sem A P,actual_marked_nonzero A P]
      exact (C0).noZero A.zero
    have hgood:(NumericTerminal A P true e (oneA A) d∧NumericSat A P (oneA A))∨
        (NumericTerminal A P false e (oneA A) d∧¬NumericSat A P (oneA A)) :=
      Classical.byContradiction (fun hn=>h (oneA A) ⟨hz,hn⟩)
    rcases hgood with ⟨ht,_⟩|⟨ht,_⟩ <;> exact numeric_terminal_implies_valid A P _ _ _ _ ht

#print axioms terminal_finite_exact
#print axioms numeric_terminal_invalid_input
#print axioms numericD_no_separate_valid
end ATG.PAResearch.L2581
