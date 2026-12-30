import PhaseBounds3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "q" => num M 66

include P in
theorem delimRange3181(F N x u v row p s h:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:delimOwnerRel3117 A P p s h row F N x u v):
    p=A.zero∧ltP A s q∧leP A h (A.succ (A.mul three N)):=by
  obtain ⟨start,L,i,r0,hcl,hr,hg⟩:=g
  have hn:leP A (A.succ (A.add start i)) N:=(delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hc hg hr).1
  have hb:leP A (A.add (A.succ (A.mul three (A.add start i))) three) (A.succ (A.mul three N)):=by
    rw [succ_add A C,←(C).mulS];exact succMono3181 A P _ _ (mul_mono_left A C _ _ three hn)
  have hphase:∀m:Nat,m≤3→delimPhaseRel3117 A P p s h row r0 (A.add start i) m→
      p=A.zero∧ltP A s q∧leP A h (A.add (A.succ (A.mul three (A.add start i))) three):=by
    intro m hm hg
    unfold delimPhaseRel3117 at hg
    apply phaseRange3181 A P _ _ _ _ _ _ _ _ _ _ hg <;> unfold base <;> omega
  have hh:p=A.zero∧ltP A s q∧leP A h (A.add (A.succ (A.mul three (A.add start i))) three):=by
    rcases hg with ⟨first,_,_,g⟩|⟨sat,_,_,g⟩
    · cases first <;> exact hphase _ (by decide) g
    · cases sat <;> exact hphase _ (by decide) g
  exact ⟨hh.1,hh.2.1,le_trans A C _ _ _ hh.2.2 hb⟩
#print axioms delimRange3181
end ATG.PAResearch.L2781
