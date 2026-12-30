import ReadyAdvanceInit3173
import ReadyAdvance3157
import ReadyInductionInit3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

-- Exact internal induction over every marked assignment if all of
-- them fail. Fixed common paid T accounts for all 2^n trials.
include P in
theorem prefixFailedInduction3173(F N u v T p r limit:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hp:PowGraph A P (twoA A) (A.mul three N) p)
    (hr:PowGraph A P (twoA A) (A.succ (A.mul three N)) r)
    (hdouble:r=A.add p p)(hlim:leP A limit p)
    (hfailed:∀k,ltP A (A.succ k) limit→¬∀start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M F N) start L) (fun i=>(M).bit i (A.add p k)))
    (hn:leP A (A.mul three N) T)(h1:leP A (oneA A) T)
    (hroom:leP A (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) p)) T):
    ∀k,ltP A k limit→∃origin W,
      leP A origin (A.add (parserStart3085 A (A.mul three N)) (A.mul (trialBudget3157 A P N u v) k))∧
      ReadyInit3173 A P (A.add p k) origin W (A.mul three N) T F:=by
  let n:=A.mul three N
  let init:=parserStart3085 A n
  let budget:=trialBudget3157 A P N u v
  obtain ⟨x,hx,hbits⟩:=zeroAssignment3053 A P n
  have he:=zeroAssignmentValue3157 A P n p r x hp hr hx hbits
  subst x
  obtain ⟨W,hw,hinit⟩:=readyInit3157 A P F N p u v T hg hc hbits
    (le_trans A C _ _ _ (add_ge_left A _ _) hroom)
  have hpos:ltP A A.zero init:=by
    unfold init parserStart3085
    exact lt_le_trans A C _ _ _ (succ_pos A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
  refine boundedReadyInduction3173 A P p init budget n T F limit ⟨W,hw,hpos,hinit⟩ ?_
  intro k origin W hlt ho hready
  have hltp:ltP A (A.succ k) p:=lt_le_trans A C _ _ _ hlt hlim
  have hkp:ltP A k p:=lt_trans A C _ _ _ (lt_self_succ A C _) hltp
  have hxlt:ltP A (A.add p k) r:=by rw [hdouble];exact add_lt_mono_left A C _ _ p hkp
  have hnext:ltP A (A.succ (A.add p k)) r:=by rw [←(C).addS,hdouble];exact add_lt_mono_left A C _ _ p hltp
  have hlen:=assignmentIndex2941 A P n p k hp hkp
  have hkroom:leP A (A.add origin budget) T:=by
    have h:=roomAdvance3157 A P init k budget origin (A.add origin budget) ho (le_refl A C _)
    exact le_trans A C _ _ _ h (le_trans A C _ _ _ (add_mono_left A C _ _ init (mul_mono_left A C _ _ budget (lt_le A _ _ hltp))) hroom)
  obtain ⟨origin',W',ho',hready'⟩:=readyAdvance3173 A P F N (A.add p k) u v T origin W p r hg
    (hfailed k hlt) hc hready hp hr hlen hnext hn h1 hkroom
  rw [←(C).addS] at hready'
  exact ⟨origin',W',roomAdvance3157 A P init k budget origin origin' ho ho',hready'⟩

#print axioms prefixFailedInduction3173
end ATG.PAResearch.L2781
