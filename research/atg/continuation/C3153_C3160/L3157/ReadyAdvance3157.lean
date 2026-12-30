import ReadyGrammar3157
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

-- Attach a fresh descriptor on the current ready parser entry,
-- preserving every earlier native step; no old descriptor needed.
include P in
theorem readyAttach3157(F N x u v T origin W0:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hready:Ready3157 A P x origin W0 (A.mul three N) T F)
    (hroom:leP A origin T):
    ∃W,Ready3157 A P x origin W (A.mul three N) T F∧
      PackedFullFrames3125 A P F N x u v T origin W:=by
  obtain ⟨_,hrank0,hprefix,hstart⟩:=hready
  let n:=A.mul three N
  obtain ⟨W1,_,hrank1,hframe⟩:=fullOwnersPacked3117 A P F N x u v T origin hcount
  have f0:=hframe A.zero A.zero (num M (base 0)) (oneA A) (by rw [(C).add0];exact hroom)
    (initialOwner3125 A P F N x u v hg hcount)
  rw [(C).add0] at f0
  have hshared:=sameFrameAgree3149 A P n T x origin (oneA A) (num M (base 0)) A.zero A.zero W0 W1 hstart f0
  obtain ⟨W,hst,hrank,_,hpost,hdy,_⟩:=dynamicSplice3149 A P n T origin W0 W1 F hrank0 hrank1 hshared
  have hpre:=sharedPrefixTransfer3149 A P n T origin W0 W F hroom hprefix hdy
  have fstart:=rowFrameTransfer3149 A P n T origin x (oneA A) (num M (base 0)) A.zero A.zero W1 W (hpost _ hroom (le_refl A C _)) f0
  refine ⟨W,⟨hst,hrank,hpre,fstart⟩,?_⟩
  intro row p s h ht ho
  exact rowFrameTransfer3149 A P n T _ x h s p A.zero W1 W (hpost _ ht (add_ge_left A _ _)) (hframe row p s h ht ho)

-- The actual ready state successor in every literal PA model:
-- uniform budget and no explicit bad clause or carry cut premise.
include P in
theorem readyAdvance3157(F N x u v T origin W0 p r:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hf:¬∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
       RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i x))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hready:Ready3157 A P x origin W0 (A.mul three N) T F)
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hx:(M).length x=A.succ (A.mul three N))(hnf:ltP A (A.succ x) r)
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add origin (trialBudget3157 A P N u v)) T):
    ∃origin' W,leP A origin' (A.add origin (trialBudget3157 A P N u v))∧
      Ready3157 A P (A.succ x) origin' W (A.mul three N) T F:=by
  classical
  have horigin:leP A origin T:=le_trans A C _ _ _ (add_ge_left A _ _) hroom
  obtain ⟨W0',⟨_,hrank,hprefix,hstart⟩,hframe⟩:=readyAttach3157 A P F N x u v T origin W0 hg hcount hready horigin
  have hbad:∃bad,failedClauseRel3125 A P bad F N x:=by
    push_neg at hf
    obtain ⟨start,L,hc,hfail⟩:=hf
    obtain ⟨ep,he,_,hclose,_⟩:=hc.2
    have hep:A.succ ep=L:=by rw [←scEq3005 A P];exact he
    exact ⟨start,L,ep,hc,hep,hclose,hfail⟩
  obtain ⟨bad,hbad,hno⟩:=firstFailure3125 A P F N x hbad
  obtain ⟨B,ep,hb,hep,hclose,hfail⟩:=hbad
  obtain ⟨cut,hcut,hlower,hzero⟩:=nonfinalCut3157 A P _ p r x hp hr hx hnf
  have hbnd:=trialFinishBound3157 A P F N u v origin bad B ep cut hb hep hcount hcut
  have ht:=le_trans A C _ _ _ hbnd hroom
  obtain ⟨W,hst,hrank',hprefix',hnext⟩:=advancePrefix3149 A P F N x u v T origin W0' bad B ep cut hg hb hep hclose hfail hno hcount hframe hprefix hn h1 hcut hlower hzero ht hrank
  have f0:=hnext A.zero A.zero (num M (base 0)) (oneA A)
    (by rw [(C).add0];exact ht) (initialOwner3125 A P F N (A.succ x) u v hg hcount)
  rw [(C).add0] at f0
  exact ⟨_,W,hbnd,hst,hrank',hprefix',f0⟩

-- Initialization starting from the actual zero marked assignment;
-- covers every physical row before original parser entry.
include P in
theorem readyInit3157(F N x u v T:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hz:∀j,ltP A j (A.mul three N)→¬(M).bit j x)
    (ht:leP A (parserStart3085 A (A.mul three N)) T):
    ∃W,Ready3157 A P x (parserStart3085 A (A.mul three N)) W (A.mul three N) T F∧
      Eval M (stepEnvI M q b (A.mul three N) T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0):=by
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
  exact ⟨W,⟨hst,hrank,pre,hentry⟩,hinit⟩

#print axioms readyAttach3157
#print axioms readyAdvance3157
#print axioms readyInit3157
end ATG.PAResearch.L2781
