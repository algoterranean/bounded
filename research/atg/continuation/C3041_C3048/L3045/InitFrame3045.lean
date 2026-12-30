import Initial3029
import PieceFormula3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Physical initial row, independent of input length, with only the
-- actual control slots and no tape-cell bits at all.
include P in
theorem initRule3045(n T W:A.α)
    (hW:∀off,ltP A off (width2965 A P q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) A.zero off) W↔
        ltP A off (cellBase2965 A P q n T)∧freeCtlSpec3013 A P
          (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) A.zero A.zero A.zero off)):
    initialI3029 M q b n T W:=by
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let B:=cellBase2965 A P q n T
  have hzero:ltP A A.zero QB:=by
    change ltP A A.zero (A.add q (num M 2))
    exact lt_le_trans A C _ _ _ (by rw [numSucc2973 A P 65];exact succ_pos A C _) (add_ge_left A _ _)
  have hn0:ltP A A.zero (A.add n (num M 2)):=by
    have h2:ltP A A.zero (num M 2):=by rw [numSucc2973 A P 1];exact succ_pos A C _
    exact lt_le_trans A C _ _ _ h2 (add_ge_right A C _ _)
  have hctl(off:A.α)(hoff:ltP A off B):
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) A.zero off) W↔
        freeCtlSpec3013 A P QB HB (A.succ T) A.zero A.zero A.zero off:=by
    have hlt:ltP A off (width2965 A P q n T):=by
      rw [widthExact2965 A P]
      exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
    exact (hW off hlt).trans ⟨And.right,fun hf=>⟨hoff,hf⟩⟩
  refine ⟨?_,?_,?_⟩
  · rw [show (M).zero=A.zero from rfl,stateAddr2973 A P,hctl _ (stateBelow2973 A P q n T _ hzero)]
    exact Or.inl rfl
  · rw [show (M).zero=A.zero from rfl,inputAddr2973 A P,hctl _ (inputBelow2973 A P q n T _ hn0)]
    exact Or.inr (Or.inl rfl)
  · intro j _ hj
    have hj':ltP A j (num M 5):=((le_lt_or_eq A C _ _).mp hj.1).resolve_right hj.2
    refine ⟨?_,?_⟩
    · have hoff:ltP A (rowAddr2965 A HB (A.succ T) j A.zero) B:=by
        change ltP A (rowAddr2965 A HB (A.succ T) j A.zero) (A.add HB (A.mul (num M 5) (A.succ T)))
        exact rowAddrBound2965 A P _ _ _ _ _ hj' (succ_pos A C _)
      rw [show (M).zero=A.zero from rfl,anyHeadAddr2989 A P,hctl _ hoff]
      have hbase:leP A QB HB:=add_ge_left A _ _
      have hhi:ltP A (A.add QB A.zero) HB:=add_lt_mono_left A C _ _ QB hn0
      apply (freeHeadCtl3013 A P QB HB (A.succ T) A.zero A.zero A.zero j A.zero hbase hzero hhi
        (succ_pos A C _) (succ_pos A C _) hj' (succ_pos A C _)).mpr
      rcases zero_or_succ A C j with rfl|⟨l,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨succ_pos A C _,rfl⟩
    · intro p hp
      let k:=cellIndex2973 A T j p
      have hk:ltP A k (A.mul (num M 5) (A.succ T)):=cellIndexBound2973 A P T j p hj' hp
      have hb(r:A.α)(hr:r=A.zero∨r=oneA A):
          ¬(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) A.zero
            (A.add B (prependBit A k r))) W:=by
        have hoff:ltP A (A.add B (prependBit A k r)) (width2965 A P q n T):=by
          rw [widthExact2965 A P]
          exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T k r hk hr)
        intro hb
        exact lt_not_le A C _ _ ((hW _ hoff).mp hb).1 (add_ge_left A B _)
      exact Or.inl ⟨rfl,by rw [show (M).zero=A.zero from rfl,allCellAddr2973 A P];exact hb _ (Or.inl rfl),
        by rw [show (M).zero=A.zero from rfl,allCellAddrLow2973 A P];exact hb _ (Or.inr rfl)⟩

include P in
theorem actualInitGrid3045(n T F:A.α):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0):=by
  let rank:=embedWord2973 A nativeRankMarked2981
  let B:=cellBase2965 A P q n T
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let ρ:=pieceEnv3021 A n A.zero B QB HB (A.succ T) A.zero A.zero rank A.zero A.zero A.zero A.zero A.zero
  obtain ⟨W,hlen,hh,hr⟩:=shiftedGrid2989 A P (substF prefixCtrlMap3021 freeControlD3013) rankHeader2997
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) A.zero ρ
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
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,?_⟩
  apply (initialExact3029 M q b n T codeW W F).mpr
  apply initRule3045 A P n T W
  intro off hoff
  have hr0:=hr A.zero off (by rw [(C).add0];exact succ_pos A C _) hoff
  rw [(C).add0] at hr0
  rw [hr0,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (Arithmetic.push off (Arithmetic.push A.zero ρ)) prefixCtrlMap3021=
      Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n A.zero B
        (controlsEnv2973 A QB HB (A.succ T) A.zero A.zero))):=by
    funext j;rcases j with _|_|_|_|_|_|_|_|_|j <;> rfl
  rw [hm]
  exact freeControlExact3013 A P n A.zero B QB HB (A.succ T) A.zero A.zero A.zero off

#print axioms initRule3045
#print axioms actualInitGrid3045
end ATG.PAResearch.L2781
