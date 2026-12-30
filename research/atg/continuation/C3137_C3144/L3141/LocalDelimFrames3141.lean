import DelimiterFrames3117
import ClauseGrammarSteps3085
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

-- Same W's first three delimiter frames. Their fourth frame must
-- come from a verified adjacent owner (or failed-clause exit).
include P in
theorem delimPackedFrames3141(F N x u v T origin W start L i:A.α)(m:Nat)
    (hframe:∀row p s h,leP A row (A.add (parserTime3093 A P u v (A.add start i)) three)→leP A (A.add origin row) T→fullOwnerRel3117 A P p s h row F N x u v→
        RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hroom:leP A (A.add origin (A.add (parserTime3093 A P u v (A.add start i)) three)) T)
    (hm:∀p s h row,delimPhaseRel3117 A P p s h row (parserTime3093 A P u v (A.add start i)) (A.add start i) m→
      delimModesRel3117 A P p s h row F N x start L i (parserTime3093 A P u v (A.add start i))):
    let t:=A.add start i
    let r:=A.add origin (parserTime3093 A P u v t)
    RowFrame3021 A P q b (A.mul three N) T x W r (A.succ (A.mul three t)) (num M (base m)) A.zero A.zero∧
    RowFrame3021 A P q b (A.mul three N) T x W (sc M r) (A.succ (A.succ (A.mul three t))) (num M (first m 0)) A.zero A.zero∧
    RowFrame3021 A P q b (A.mul three N) T x W (sc M (sc M r)) (A.succ (A.succ (A.succ (A.mul three t)))) (num M (second m 0)) A.zero A.zero:=by
  dsimp only
  let t:=A.add start i
  let r:=parserTime3093 A P u v t
  have hb:leP A r (A.add r three):=add_ge_left A _ _
  have hs:leP A (A.succ r) (A.add r three):=by
    rw [addThree3109 A P];simp only [scEq3005 A P]
    exact lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))
  have hss:leP A (A.succ (A.succ r)) (A.add r three):=by
    rw [addThree3109 A P];simp only [scEq3005 A P]
    exact lt_le A _ _ (lt_self_succ A C _)
  have baseRange:leP A (A.add origin r) T:=le_trans A C _ _ _ (add_mono_left A C _ _ origin (add_ge_left A _ _)) hroom
  have sRange:leP A (A.add origin (A.succ r)) T:=by
    apply le_trans A C _ _ _ _ hroom
    apply add_mono_left A C
    rw [addThree3109 A P];simp only [scEq3005 A P]
    exact lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))
  have ssRange:leP A (A.add origin (A.succ (A.succ r))) T:=by
    apply le_trans A C _ _ _ _ hroom
    apply add_mono_left A C
    rw [addThree3109 A P];simp only [scEq3005 A P]
    exact lt_le A _ _ (lt_self_succ A C _)
  have hfirst:num M (first m 0)=A.add (num M (base m)) (num M 1):=by
    unfold first;rw [Nat.add_zero,numAdd2973 A P]
  have hsecond:num M (second m 0)=A.add (num M (base m)) three:=by
    unfold second;rw [Nat.add_zero,numAdd2973 A P]
  refine ⟨?_,?_,?_⟩
  · exact hframe r _ _ _ hb baseRange (Or.inr (Or.inl ⟨start,L,i,r,hc,rfl,hm _ _ _ _ (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩))
  · rw [scEq3005 A P,←(C).addS,hfirst]
    exact hframe (A.succ r) _ _ _ hs sRange (Or.inr (Or.inl ⟨start,L,i,r,hc,rfl,hm _ _ _ _ (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))⟩))
  · rw [scEq3005 A P,scEq3005 A P,←(C).addS,←(C).addS,hsecond]
    exact hframe (A.succ (A.succ r)) _ _ _ hss ssRange (Or.inr (Or.inl ⟨start,L,i,r,hc,rfl,hm _ _ _ _ (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))⟩))

#print axioms delimPackedFrames3141
end ATG.PAResearch.L2781
