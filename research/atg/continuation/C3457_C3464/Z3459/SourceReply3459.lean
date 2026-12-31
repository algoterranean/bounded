import UnitChild3459
import Outcome3277
import AllPrefix3339
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3269 ATG.PAResearch.L3277
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Genuine first source records on the exact readback word. No clock
-- annotations assumed for the actual source record extracted by wrapper.
include P in
theorem firstRecordSigns3459(e F q b n t Z q' b' n' t' Z':A.α)(v w:Bool)
    (hv:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v))
    (hw:Eval M (stepEnvI M q' b' n' t' A.zero A.zero) (stringsI M e Z' F) (firstRecord w)):
    v=w:=by
  have hV:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F v).mp hv).1
  have hW:=prefixFromTrace3269 A P q' b' n' t' e Z' F ((firstRecordExact3229 A P q' b' n' t' e Z' F w).mp hw).1
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e Z Z' hV.static hW.static
  have hn:n=n':=(C).inj _ _ (hV.lenF.symm.trans hW.lenF)
  subst q';subst b';subst n'
  rcases L2525.le_total A C t t' with ht|ht
  · exact (orderedTerminal3269 A P q b n t' t e Z' Z F w v ht hw hv).2.symm
  · exact (orderedTerminal3269 A P q b n t t' e Z Z' F v w ht hv hw).2

include P in
theorem headMarkCheck3459(F N:A.α)(h:@RawHead3331 M F N):
    Check A P markCheckD (fun _=>F):=by
  rw [markCheck_exact A P,actual_marker_sem A P]
  exact ⟨A.mul (nv M 3) N,h.1,h.2⟩

-- Ordinary historical source D correctness for code e,d forces the
-- sign of ANY genuine first record of e on the exact child, even if
-- that extracted record doesn't carry the original solver degree d.
include P in
theorem sourceRecordCorrect3459(e d F N q b n t Z:A.α)(v:Bool)
    (hsolve:∀z,¬NumericBad A P e d z)(hhead:@RawHead3331 M F N)
    (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v)):
    if v then NumericSat A P F else ¬NumericSat A P F:=by
  have hc:(NumericTerminal A P true e F d∧NumericSat A P F)∨
      (NumericTerminal A P false e F d∧¬NumericSat A P F):=by
    by_contra hn
    exact hsolve F ⟨headMarkCheck3459 A P F N hhead,hn⟩
  rcases hc with ⟨ht,hs⟩|⟨ht,hs⟩
  · obtain ⟨q',b',n',t',Z',T,hrec',_,_⟩:=powerFirst3277 A P true e F d ht
    have he:=firstRecordSigns3459 A P e F q b n t Z q' b' n' t' Z' v true hrec hrec'
    subst v;exact hs
  · obtain ⟨q',b',n',t',Z',T,hrec',_,_⟩:=powerFirst3277 A P false e F d ht
    have he:=firstRecordSigns3459 A P e F q b n t Z q' b' n' t' Z' v false hrec hrec'
    subst v;exact hs

include P in
theorem numericSatGlobal3459(F N:A.α)(h:@RawHead3331 M F N)(hn:ltP A A.zero N):
    NumericSat A P F↔∃a,GlobalRawVerifier M F a N:=by
  unfold NumericSat
  exact exists_congr (fun a=>rawCheck_iff_global3339 A P F a N h hn)

include P in
theorem unitTokensPositive3459(v N:A.α):ltP A A.zero (A.add N (unitTokens3459 A P v)):=by
  have h5:ltP A A.zero (nv M 5):=by rw [numNV3085 A P];exact ATG.PAResearch.A3377.numeralLt A P 0 5 (by decide)
  exact lt_le_trans A C _ _ _ h5 (L2525.le_trans A C _ _ _ (add_ge_right A C v _) (add_ge_right A C N _))

-- Apply actual source sign to the numeric child verifier relation.
-- Negative first record rules out exactly the requested bit choice,
-- rather than the parent formula itself.
include P in
theorem sourceUnitReply3459(e d F N U v pol q b n t Z:A.α)(ans:Bool)
    (hsolve:∀z,¬NumericBad A P e d z)
    (hhead:@RawHead3331 M U (A.add N (unitTokens3459 A P v)))
    (hval:∀a,GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
      GlobalRawVerifier M F a N∧((M).bit v a↔pol=oneA A))
    (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z U) (firstRecord ans)):
    if ans then ∃a,GlobalRawVerifier M F a N∧((M).bit v a↔pol=oneA A)
    else ∀a,GlobalRawVerifier M F a N→¬((M).bit v a↔pol=oneA A):=by
  have hs:=sourceRecordCorrect3459 A P e d U (A.add N (unitTokens3459 A P v)) q b n t Z ans hsolve hhead hrec
  have hglobal:=numericSatGlobal3459 A P U _ hhead (unitTokensPositive3459 A P v N)
  cases ans
  · intro a ha hb
    exact hs (hglobal.mpr ⟨a,(hval a).mpr ⟨ha,hb⟩⟩)
  · obtain ⟨a,ha⟩:=hglobal.mp hs
    exact ⟨a,(hval a).mp ha⟩

#print axioms firstRecordSigns3459
#print axioms headMarkCheck3459
#print axioms sourceRecordCorrect3459
#print axioms numericSatGlobal3459
#print axioms unitTokensPositive3459
#print axioms sourceUnitReply3459
end ATG.PAResearch.Z3459
