import GoodGrammar3181
import TrialBound3157
import AssignmentEnds3157
import PreludeDynamics3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

-- Initialization starting from the actual zero marked assignment;
-- covers every physical row before original parser entry.
include P in
theorem readyInit3189(F N x u v T:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hz:∀j,ltP A j (A.mul three N)→¬(M).bit j x)
    (ht:leP A (parserStart3085 A (A.mul three N)) T):
    ∃W,ReadyGood3181 A P x (parserStart3085 A (A.mul three N)) W (A.mul three N) T F:=by
  let n:=A.mul three N
  let R:=A.succ (A.succ n)
  let S:=A.add R (A.succ n)
  obtain ⟨W,hst,hrank,hpre,hframe⟩:=preludeFull3125 A P F N x u v T hg hc ht
  obtain ⟨hinit,hzero,hscan,hscanEnd,hrew,hrewEnd,hreset,hresetEnd,hentry⟩:=preludeDynamics3085 A P n T x W F ht hz hrank hpre
  have pre0:PrefixSteps3149 A P n T (oneA A) W F:=by
    intro i hi
    have he:i=A.zero:=by
      have hh:leP A i A.zero:=(lt_succ_le A C _ _).mp hi
      exact ((le_lt_or_eq A C _ _).mp hh).resolve_left (not_lt_zero A C _)
    rw [he];exact hzero
  have scan:PrefixSteps3149 A P n T (A.succ n) W F:=by
    have h:=appendPrefix3149 A P n T (oneA A) n W F pre0
      (fun k hk=>by rw [add_comm A C,add_one A C];exact hscan k hk)
    rw [add_comm A C,add_one A C] at h
    exact h
  have stepAdd(o:A.α)(hpre:PrefixSteps3149 A P n T o W F)
      (hstep:Eval M (stepEnvI M q b n T o A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)):
      PrefixSteps3149 A P n T (A.succ o) W F:=by
    intro i hi
    rcases (lt_succ_cases A C _ _).mp hi with h|he
    · exact hpre i h
    · rw [he];exact hstep
  have preR:PrefixSteps3149 A P n T R W F:=stepAdd _ scan hscanEnd
  have rew:PrefixSteps3149 A P n T (A.add R n) W F:=appendPrefix3149 A P n T R n W F preR hrew
  have preS:PrefixSteps3149 A P n T S W F:=by
    dsimp [S];rw [(C).addS];exact stepAdd _ rew hrewEnd
  have rest:PrefixSteps3149 A P n T (A.add S (A.succ n)) W F:=appendPrefix3149 A P n T S (A.succ n) W F preS hreset
  have pre:PrefixSteps3149 A P n T (parserStart3085 A n) W F:=by
    change PrefixSteps3149 A P n T (A.add S (A.succ (A.succ n))) W F
    rw [(C).addS];exact stepAdd _ rest hresetEnd
  have hpos:ltP A A.zero (parserStart3085 A n):=by
    unfold parserStart3085
    exact lt_le_trans A C _ _ _ (succ_pos A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
  have hn:leP A n (parserStart3085 A n):=by
    unfold parserStart3085
    exact le_trans A C _ _ _ (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
  exact ⟨W,⟨⟨hst,hrank,pre,hentry⟩,hpos,hinit⟩,hn,preludeShape3181 A P n T x W ht hpre⟩

#print axioms readyInit3189
end ATG.PAResearch.L2781
