import PhaseBounds3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

def LiveRow3181(n T i W:A.α):Prop:=
  ¬(M).bit (stateAtI M q b n T i q) W∧¬(M).bit (stateAtI M q b n T i (sc M q)) W

include P in
theorem frameLive3181(n T x W row h s head cursor:A.α)(hs:ltP A s q)
    (hh:leP A h (A.succ n))(hp:leP A head T)
    (f:RowFrame3021 A P q b n T x W row h s head cursor):
    LiveRow3181 A P n T row W:=by
  have hq:ltP A q (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P 66 67 (by decide))
  have hq':ltP A (sc M q) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67,scEq3005 A P,numSucc2973 A P 66]
    exact lt_self_succ A C _
  have hhi:ltP A h (A.add n (num M 2)):=by
    rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hh
  have hbit:∀j,ltP A j (qSize2973 A P q)→((M).bit (stateAtI M q b n T row j) W↔j=s):=
    (frameOneHot3021 A P q b n T x W h s row head cursor (lt_trans A C _ _ _ hs hq) hhi hp f).1
  exact ⟨fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ ((hbit q hq).mp he ▸ hs),
    fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ ((hbit (sc M q) hq').mp he ▸
      lt_trans A C _ _ _ hs (by rw [scEq3005 A P];exact lt_self_succ A C _))⟩
include P in
theorem liveAgree3181(n T i U V:A.α)(h:RowAgree3149 A P n T i U V):
    LiveRow3181 A P n T i U↔LiveRow3181 A P n T i V:=by
  unfold LiveRow3181
  have hq:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  exact and_congr (not_congr (stateAgree3149 A P n T i U V q h hq))
    (not_congr (stateAgree3149 A P n T i U V (sc M q) h (le_refl A C _)))
#print axioms frameLive3181
#print axioms liveAgree3181
end ATG.PAResearch.L2781
