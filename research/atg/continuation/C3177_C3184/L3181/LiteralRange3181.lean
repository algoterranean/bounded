import LiteralGlobalRun3133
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
theorem literalRange3181(F N x u v row p s h:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:literalOwnerRel3109 A P p s h row F N x u v):
    leP A p (A.mul three N)∧ltP A s q∧leP A h (A.succ (A.mul three N)):=by
  obtain ⟨start,L,i,a,pol,r0,hcl,hl,hr,sat,pos,val,hs,hp,hv,geom⟩:=g
  let j:=A.mul three (A.add start i)
  let J:=A.add (A.succ j) three
  let H0:=A.add J (A.mul three (A.succ a))
  have hbound:leP A (A.add H0 three) (A.succ (A.mul three N)):=by
    dsimp [H0,J,j]
    rw [literalHeadEnd3181 A P]
    exact succMono3181 A P _ _ (mul_mono_left A C _ _ three (literalTimeSpan3109 A P F N start L i a pol u v hc hl).1)
  have hna:=rawNameBound3133 A P F N start L i a pol hl
  have hA:leP A (A.succ a) (A.mul three N):=(succ_le_lt A C _ _).mpr hna
  have hsign:∀p s h row,phaseGraph3101 A p s h row r0 (A.succ j) (num M (base (clauseMode3077 sat))) A.zero (num M 1) (num M 4)→p=A.zero∧ltP A s q∧leP A h J:=by
    intro p s h row hg
    cases sat <;> exact phaseRange3181 A P _ _ _ _ _ _ _ _ _ _ hg (by decide) (by decide) (by decide)
  have hstroke:∀p s h row r0 h0 k,phaseGraph3101 A p s h row r0 h0 (num M (base (literalMode3077 sat pos))) k (num M 2) (num M 5)→p=k∧ltP A s q∧leP A h (A.add h0 three):=by
    intro p s h row r0 h0 k hg
    cases sat <;> cases pos <;> exact phaseRange3181 A P _ _ _ _ _ _ _ _ _ _ hg (by decide) (by decide) (by decide)
  change phaseGraph3101 A p s h row r0 (A.succ j) _ _ _ _∨
      (∃k,leP A k a∧phaseGraph3101 A p s h row _ (A.add J (A.mul three k)) _ k _ _)∨
      phaseGraph3101 A p s h row _ H0 _ (A.succ a) _ _∨(∃k,A.add k p=a∧row=_∧h=A.add H0 three∧s=_) at geom
  rcases geom with g|⟨k,hk,g⟩|g|⟨k,hkp,_,hh,hst⟩
  · obtain ⟨rfl,hs,hh⟩:=hsign _ _ _ _ g
    exact ⟨zero_le A C _,hs,le_trans A C _ _ _ hh (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) hbound))⟩
  · obtain ⟨hpk,hs,hh⟩:=hstroke _ _ _ _ _ _ _ g
    have hm:leP A (A.add (A.mul three k) three) (A.mul three (A.succ a)):=by
      rw [←(C).mulS];exact mul_mono_left A C _ _ three (succMono3181 A P _ _ hk)
    have hb:leP A (A.add (A.add J (A.mul three k)) three) H0:=by
      rw [add_assoc A C];exact add_mono_left A C _ _ J hm
    exact ⟨hpk.symm ▸ le_trans A C _ _ _ hk (lt_le A _ _ hna),hs,le_trans A C _ _ _ hh (le_trans A C _ _ _ hb (le_trans A C _ _ _ (add_ge_left A _ _) hbound))⟩
  · obtain ⟨hpk,hs,hh⟩:=hstroke _ _ _ _ _ _ _ g
    exact ⟨hpk.symm ▸ hA,hs,le_trans A C _ _ _ hh hbound⟩
  · have hpa:leP A p a:=hkp ▸ add_ge_right A C _ _
    have hstate:ltP A s q:=by
      rw [hst]
      cases sat <;> cases pos <;> cases val <;>
        (rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by decide)))
    exact ⟨le_trans A C _ _ _ hpa (lt_le A _ _ hna),hstate,hh.symm ▸ hbound⟩
#print axioms literalRange3181
end ATG.PAResearch.L2781
