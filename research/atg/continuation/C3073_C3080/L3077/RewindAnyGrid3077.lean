import FrameExtract3021
import RewindFormula3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- One actual packed marked word, not two composable witnesses.
include P in
theorem rewindAnyGrid3077(n T x h start cut:A.α)(s t:Nat):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      (∀k p,leP A (A.add start k) T→A.add k p=cut→
        RowFrame3021 A P q b n T x W (A.add start k) h (num M s) p A.zero)∧
      (∀k,leP A (A.add start k) T→ltP A cut k→
        RowFrame3021 A P q b n T x W (A.add start k) h (num M t) A.zero A.zero):=by
  let rank:=embedWord2973 A nativeRankMarked2981
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let B:=cellBase2965 A P q n T
  let ρ:=pieceEnv3021 A n x B QB HB (A.succ T) h (num M s) rank cut x A.zero A.zero (num M t)
  obtain ⟨W,hlen,hh,hr⟩:=shiftedGrid2989 A P rewD3037 rankHeader2997
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) start ρ
  have hR:rankSize2965 A P q b=num M 476:=rankAreaI2997 A P
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hR]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) (rankSize2965 A P q b):=by
      rw [hR,show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    rw [hh _ hj',pieceRankHeader3021 A P]
    exact embedWordBit2973 A P _ _
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,hbit,?_,?_⟩
  · intro k p hk hc off hof
    rw [hr k off ((lt_succ_le A C _ _).mpr hk) hof,
      rewEval3037 A P n x B QB HB (A.succ T) h (num M s) rank cut x A.zero A.zero (num M t) k off]
    constructor
    · rintro (⟨p',hp',hf⟩|⟨hlt,_⟩)
      · have he:p'=p:=add_cancel_left A C _ _ _ (hp'.trans hc.symm)
        exact he ▸ hf
      · exact False.elim (lt_not_le A C _ _ hlt ⟨p,hc⟩)
    · exact fun hf=>Or.inl ⟨p,hc,hf⟩
  · intro k hk hc off hof
    rw [hr k off ((lt_succ_le A C _ _).mpr hk) hof,
      rewEval3037 A P n x B QB HB (A.succ T) h (num M s) rank cut x A.zero A.zero (num M t) k off]
    constructor
    · rintro (⟨p,hp,_⟩|⟨_,hf⟩)
      · exact False.elim (lt_not_le A C _ _ hc ⟨p,hp⟩)
      · exact hf
    · exact fun hf=>Or.inr ⟨hc,hf⟩

#print axioms rewindAnyGrid3077
end ATG.PAResearch.L2781
