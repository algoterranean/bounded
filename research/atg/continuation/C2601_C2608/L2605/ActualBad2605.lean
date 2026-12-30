import NativeEval2605
import BadExec2605
namespace ATG.PAResearch.L2605
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open ATG.TwoSorted PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.ActualDecisionSyntax
open PaperI.Native PaperI.TerminalFormula
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
local notation "M" => actual_PA_words S P
set_option maxHeartbeats 1500000


theorem raw_bool_exact (z w:Nat):rawBool z w=true↔Check S P rawCheckD (rawEnv S z w):=by
  rw [rawCheck_exact]
  exact form_eval _ _ _


theorem sat_bool_exact (z:Nat):satBool z=true↔NumericSat S P z := by
  rw [numeric_sat_finite S P]
  unfold satBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,hw,hb⟩
    refine ⟨(2^(lenNat z+2):Nat),?_,w,(std_lt _ _).mpr (List.mem_range.mp hw),(raw_bool_exact _ _).mp hb⟩
    apply (power_std _ _ _).mpr
    rw [length_std];rfl
  · rintro ⟨y,hy,w,hw,hb⟩
    have he: y=(2^(lenNat z+2):Nat):=by
      have h: y=(2^((show Nat from (M).length z)+2):Nat):=(power_std _ _ _).mp hy
      rw [length_std] at h;exact h
    exact ⟨w,List.mem_range.mpr (he▸((std_lt _ _).mp hw)),(raw_bool_exact _ _).mpr hb⟩

theorem numeral_std (k:Nat):num S P k=k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [num_succ,ih];rfl



theorem trace_row_std (q n t:Nat):traceRowSize S P q n t=rowSizeNat q n t:=by
  unfold traceRowSize rowSizeNat
  simp only [numeral_std]
  rfl

theorem trace_size_std (q b n t:Nat):traceSize S P q b n t=traceSizeNat q b n t:=by
  unfold traceSize traceSizeNat
  rw [numeral_std,trace_row_std]
  rfl


theorem record_bool_exact (v:Bool) (e z q b n t Z:Nat):
    recordBool v e z q b n t Z=true↔Check S P (terminalCheckD v) (recordEnv S q b n t e Z z):=by
  rw [terminalCheck_exact]
  exact form_eval _ _ _


theorem terminal_scan_exact (v:Bool) (e z L n T Y:Nat):
    terminalScan v e z L n T Y=true↔
      ∃ q b t Z:Nat,q≤L∧b≤L∧t≤T∧Z<Y∧
        Check S P (terminalCheckD v) (recordEnv S q b n t e Z z) := by
  unfold terminalScan
  simp only [List.any_eq_true,List.mem_range,Nat.lt_succ_iff,record_bool_exact]
  constructor
  · rintro ⟨q,hq,b,hb,t,ht,Z,hZ,h⟩;exact ⟨q,b,t,Z,hq,hb,ht,hZ,h⟩
  · rintro ⟨q,b,t,Z,hq,hb,ht,hZ,h⟩;exact ⟨q,hq,b,hb,t,ht,Z,hZ,h⟩


theorem terminal_bool_exact (v:Bool) (e z d:Nat):
    terminalBool v e z d=true↔NumericTerminal S P v e z d:=by
  unfold terminalBool
  by_cases hz:z=0
  · rw [if_pos hz];exact ⟨fun h=>Bool.false_ne_true h |>.elim,
      fun h=>False.elim (numeric_terminal_invalid_input S P v e z d hz h)⟩
  · rw [if_neg hz,terminal_scan_exact,terminal_finite_exact]
    let L:=lenNat e
    let n:=lenNat z-1
    let T:=(n+2)^d
    let Y:=2^(traceSizeNat L L n T)
    have hlen:lenNat z=n+1:=by
      unfold n lenNat
      rw [if_neg hz];omega
    change (∃ q b t Z:Nat,q≤L∧b≤L∧t≤T∧Z<Y∧
      Check S P (terminalCheckD v) (recordEnv S q b n t e Z z))↔_
    unfold TerminalFinite
    constructor
    · rintro ⟨q,b,t,Z,hq,hb,ht,hZ,h⟩
      refine ⟨n,T,Y,?_,?_,?_,q,b,t,Z,?_,?_,(std_le _ _).mpr ht,(std_lt _ _).mpr hZ,h⟩
      · rw [length_std];exact hlen
      · exact (power_std _ _ _).mpr rfl
      · apply (power_std _ _ _).mpr
        rw [length_std,trace_size_std];rfl
      · rw [length_std];exact (std_le _ _).mpr hq
      · rw [length_std];exact (std_le _ _).mpr hb
    · rintro ⟨n',T',Y',hl,hT,hY,q,b,t,Z,hq,hb,ht,hZ,h⟩
      have hn':n'=n:=by
        rw [length_std] at hl
        change lenNat z=Nat.succ n' at hl
        exact Nat.succ.inj (hl.symm.trans hlen)
      subst n'
      have ht':T'=T:=(power_std _ _ _).mp hT
      subst T'
      have hy':Y'=Y:=by
        have hy: Y'=(2^(show Nat from traceSize S P ((M).length e) ((M).length e) n T):Nat):=(power_std _ _ _).mp hY
        rw [length_std,trace_size_std] at hy
        exact hy
      subst Y'
      rw [length_std] at hq hb
      exact ⟨q,b,t,Z,(std_le _ _).mp hq,(std_le _ _).mp hb,(std_le _ _).mp ht,(std_lt _ _).mp hZ,h⟩


theorem bad_bool_exact (e d z:Nat):badBool e d z=true↔NumericBad S P e d z:=by
  unfold badBool NumericBad
  rw [markCheck_exact,actual_marker_sem S P,actual_marked_nonzero S P]
  have hs:=sat_bool_exact z
  have hy:=terminal_bool_exact true e z d
  have hn:=terminal_bool_exact false e z d
  cases hS:satBool z <;> cases hY:terminalBool true e z d <;> cases hN:terminalBool false e z d <;>
    simp_all [Bool.and_eq_true, Bool.or_eq_true, StandardNat] 

theorem actual_paid_eval {f:DFormula} (p:Paid f) (ρ:Nat→Nat):
    evalPaid badBool p ρ=true↔Arithmetic.feval S ρ f :=
  paid_standard_eval badBool bad_bool_exact p ρ

#print axioms raw_bool_exact
#print axioms sat_bool_exact
#print axioms trace_size_std
#print axioms record_bool_exact
#print axioms terminal_scan_exact
#print axioms terminal_bool_exact
#print axioms bad_bool_exact
#print axioms actual_paid_eval
end ATG.PAResearch.L2605
