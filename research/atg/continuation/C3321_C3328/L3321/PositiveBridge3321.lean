import StageClock3321
import FixedCodeProof3293
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.ActualDecisionSyntax
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

def PositiveFast3321(O:A.α):Prop:=
  ∃h,leP A (oneA A) h ∧ ∀F,F≠A.zero→NumericSat A P F→NumericTerminal A P true O F h

-- Exact solver-stage compiler obligation, bounded by actual overhead:
-- every prefix child (including a negative child) can be decided at
-- raw numeric cap s by a candidate e admitted before that stage.
def StageRelease3321(O c:A.α)(Child:A.α→A.α→Prop):Prop:=
  ∀F n e s,F≠A.zero→(M).length F=A.succ n→NumericSat A P F→ltP A e s→
    (∀J,Child F J→
      (RawTerminal3321 A P true e J s∧NumericSat A P J)∨
      (RawTerminal3321 A P false e J s∧¬NumericSat A P J))→
    ∃q b t W,leP A t (pw (A.add s (A.add n (twoA A))) c)∧
      Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M O W F) (firstRecord true)

-- Exact capped-machine compiler obligation, for arbitrary represented
-- h and one common internal degree for its compiled code. No proof
-- search or existential correct solver premise is smuggled into this:
-- sign is literally the observed positive terminal of O at clock h.
def CapCompile3321(O:A.α):Prop:=
  ∀h,leP A (oneA A) h→∃e d,leP A (oneA A) d∧NumericValid A P e∧
    ∀F,F≠A.zero→
      (NumericTerminal A P true O F h→NumericTerminal A P true e F d)∧
      (¬NumericTerminal A P true O F h→NumericTerminal A P false e F d)

include P in
theorem ordinaryToPositive3321(O a c:A.α)(Child:A.α→A.α→Prop)(ρ:A.Env)
    (hchild:∀F J n,Child F J→(M).length F=A.succ n→
      ∃m,J≠A.zero∧(M).length J=A.succ m∧leP A (A.add m (twoA A)) (pw (A.add n (twoA A)) a))
    (hstage:StageRelease3321 A P O c Child)
    (hD:feval A ρ PA_TDec):
    PositiveFast3321 A P O:=by
  obtain ⟨e,d,hd,hvalid,hdec⟩:=(actual_named_PA_nonzero A P ρ).mp hD
  let h:=stageDegree3321 A e a d
  let H:=A.succ (A.mul (A.succ h) c)
  refine ⟨H,(succ_le_lt A C _ _).mpr (succ_pos A C _),?_⟩
  intro F hF hSat
  obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hF
  let B:=A.add n (twoA A)
  let s:=pw B h
  obtain ⟨he,_,_⟩:=stageAbsorb3321 A P n e a d
  have hqueries:∀J,Child F J→
      (RawTerminal3321 A P true e J s∧NumericSat A P J)∨
      (RawTerminal3321 A P false e J s∧¬NumericSat A P J):=by
    intro J hJ
    obtain ⟨m,hm,hLen,hSize⟩:=hchild F J n hJ hn
    rcases hdec J hm with ⟨ht,hs⟩|⟨ht,hs⟩
    · have ht':NumericTerminal A P true e J d:=(numeric_terminal_exact A P _ _ _ _).mpr ht
      have hs':NumericSat A P J:=(numeric_sat_exact A P _).mpr hs
      exact Or.inl ⟨(stageContainsTerminal3321 A P n e a d J m true hLen hSize ht').2,hs'⟩
    · have ht':NumericTerminal A P false e J d:=(numeric_terminal_exact A P _ _ _ _).mpr ht
      have hs':¬NumericSat A P J:=fun h=>hs ((numeric_sat_exact A P _).mp h)
      exact Or.inr ⟨(stageContainsTerminal3321 A P n e a d J m false hLen hSize ht').2,hs'⟩
  obtain ⟨q,b,t,W,hT,hr⟩:=hstage F n e s hF hn hSat he hqueries
  have hh:leP A (oneA A) h:=(succ_le_lt A C _ _).mpr (succ_pos A C _)
  have hb1:leP A (oneA A) B:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (add_ge_right A C _ _)
  have hp:leP A t (pw B H):=le_trans A C _ _ _ hT (le_trans A C _ _ _
    (stageOverhead3321 A P n h c hh)
    (powerExpMono3321 A P B (A.mul (A.succ h) c) H hb1 (lt_le A _ _ (lt_self_succ A C _))))
  exact clippedClock3261 A P q b n t (pw B H) O W F H true hr ((powRun_graph A P _ _ _).mpr rfl) hp

include P in
theorem positiveToOrdinary3321(O:A.α)(ρ:A.Env)(hSound:Sound3293 A P O)
    (hCompile:CapCompile3321 A P O)(hPos:PositiveFast3321 A P O):feval A ρ PA_TDec:=by
  classical
  obtain ⟨h,hh,hPos⟩:=hPos
  obtain ⟨e,d,hd,hvalid,hcap⟩:=hCompile h hh
  apply (actual_named_PA_nonzero A P ρ).mpr
  refine ⟨e,d,hd,(numeric_valid_exact A P e).mp hvalid,?_⟩
  intro F hF
  obtain ⟨hYes,hNo⟩:=hcap F hF
  by_cases hSat:NumericSat A P F
  · exact Or.inl ⟨(numeric_terminal_exact A P _ _ _ _).mp (hYes (hPos F hF hSat)),(numeric_sat_exact A P _).mp hSat⟩
  · have ht:¬NumericTerminal A P true O F h:=fun ht=>hSound h F hF (Or.inl ⟨ht,hSat⟩)
    exact Or.inr ⟨(numeric_terminal_exact A P _ _ _ _).mp (hNo ht),fun h=>hSat ((numeric_sat_exact A P _).mpr h)⟩
#print axioms ordinaryToPositive3321
#print axioms positiveToOrdinary3321
end ATG.PAResearch.L3321
