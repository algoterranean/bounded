import NativeCertificateBound2845
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2701 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def pairMajorant2845 (A:Arithmetic.{0})(N B:A.α):A.α:=
  let s:=A.add N B
  A.add (A.add (sq A s) s) s

include P in
theorem pairUpper2845 {z w N B:A.α}(hz:leP A z N)(hw:leP A w B):
    leP A (pairVal A z w) (pairMajorant2845 A N B):=by
  let s:=A.add N B
  have hz':leP A z s:=le_trans A C _ _ _ hz (add_ge_left A _ _)
  have hw':leP A w s:=le_trans A C _ _ _ hw (add_ge_right A C _ _)
  classical
  unfold pairVal pairMajorant2845
  split
  · have h:=le_trans A C _ _ _
      (add_mono₂ A P _ _ _ _ (sq_mono A P hw') hz') (add_ge_left A (A.add (sq A s) s) s)
    exact h
  · exact add_mono₂ A P _ _ _ _ (add_mono₂ A P _ _ _ _ (sq_mono A P hz') hz') hw'

include P in
theorem rawBoundToCodeBound2845 (e d N B:A.α)
    (hB:∀z,ltP A z N→∃w,ltP A w B∧feval A (matrixEnv2829 A e d z w) eitherMatrix2845)
    (hraw:∃z,ltP A z N∧NumericBad A P e d z):
    ∃k,leP A k (pairMajorant2845 A N B)∧modelCoded2829 A pureSigma2Matrix2813 k e d:=by
  obtain ⟨z,hz,hbad⟩:=hraw
  obtain ⟨w,hw,hf⟩:=hB z hz
  have hpos:feval A (matrixEnv2829 A e d z w) (verdictMatrix2845 true):=by
    rcases (Arithmetic.dor_eval _ _ _ _).mp hf with hp|hn
    · exact hp
    · exact False.elim (((goodCertExact2845 A P e d z).mpr ⟨w,hn⟩) hbad)
  have hc:counterexampleRel2821 A e d z w:=
    (counterexampleExact2845 A P e d z w).mpr (Or.inr hpos)
  exact ⟨pairVal A z w,pairUpper2845 A P (lt_le A _ _ hz) (lt_le A _ _ hw),z,w,rfl,hc⟩

include P in
theorem codeBoundToRawBound2845 (e d k:A.α)(hd:leP A (oneA A) d)
    (hcode:modelCoded2829 A pureSigma2Matrix2813 k e d):
    ∃z,leP A z k∧NumericBad A P e d z:=by
  obtain ⟨z,w,hk,hf⟩:=hcode
  have hcf:counterexampleRel2821 A e d z w:=hf
  rcases (counterexampleExact2845 A P e d z w).mp hcf with hn|hp
  · exact False.elim (hn hd)
  · refine ⟨z,?_,(badCertExact2845 A P e d z).mpr ⟨w,hp⟩⟩
    rw [hk]
    exact (pair_ge2837 A P z w).1

-- In every PA model the finite two-sign witness collection exists, and
-- the polynomial pairing overhead lifts an actual raw counterexample
-- to a coded witness. No finite collection assumed as a premise.
include P in
theorem rawCodeUniform2845 (e d N:A.α):
    ∃B,(∀z,ltP A z N→∃w,ltP A w B∧feval A (matrixEnv2829 A e d z w) eitherMatrix2845)∧
      ((∃z,ltP A z N∧NumericBad A P e d z)→
        ∃k,leP A k (pairMajorant2845 A N B)∧modelCoded2829 A pureSigma2Matrix2813 k e d):=by
  obtain ⟨B,hB⟩:=collectionTotal2845 A P eitherMatrix2845 e d (bothSignTotal2845 A P e d) N
  exact ⟨B,hB,rawBoundToCodeBound2845 A P e d N B hB⟩

#print axioms pairUpper2845
#print axioms rawBoundToCodeBound2845
#print axioms codeBoundToRawBound2845
#print axioms rawCodeUniform2845
end ATG.PAResearch.L2781
