import SpliceFrame3045
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Fuse the literal increment piece with the rewind piece at actual
-- row start+cut+1. The carry false digit writes succ x and switches
-- to state2/head cut; the rewind first row has exactly those fields.
include P in
theorem fusedGrid3045(n T x h start cut:A.α):
    let R:=A.add start (A.succ cut)
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      (∀k,leP A (A.add start k) T→leP A k cut→
        RowFrame3021 A P q b n T x W (A.add start k) h (num M 6) (A.succ k) k)∧
      (∀k p,leP A (A.add R k) T→A.add k p=cut→
        RowFrame3021 A P q b n T (A.succ x) W (A.add R k) h (num M 2) p A.zero)∧
      (∀k,leP A (A.add R k) T→ltP A cut k→
        RowFrame3021 A P q b n T (A.succ x) W (A.add R k) h (num M 3) A.zero A.zero):=by
  dsimp only
  let R:=A.add start (A.succ cut)
  obtain ⟨W0,_,_,hrank0,hcarry,_⟩:=pieceGrid3021 A P n T x h start cut (A.succ x) A.zero cut (num M 2)
  obtain ⟨W1,_,_,_,hrew,hexit⟩:=rewindGrid3037 A P n T (A.succ x) h R cut
  obtain ⟨W,hlen,hstatic,hrank,hpre,hpost⟩:=spliceFrames3045 A P n T R W0 W1 hrank0
  refine ⟨W,hlen,hstatic,hrank,?_,?_,?_⟩
  · intro k hk hc
    have hR:ltP A (A.add start k) R:=add_lt_mono_left A C _ _ start ((lt_succ_le A C _ _).mpr hc)
    exact hpre _ _ _ _ _ _ hk hR (hcarry k hk hc)
  · intro k p hk he
    exact hpost _ _ _ _ _ _ hk (add_ge_left A _ _) (hrew k p hk he)
  · intro k hk hc
    exact hpost _ _ _ _ _ _ hk (add_ge_left A _ _) (hexit k hk hc)

#print axioms fusedGrid3045
end ATG.PAResearch.L2781
