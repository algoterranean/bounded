import InitScanFields3053
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Single actual full initialization allocation grid: row0 and ALL
-- state1 rows through the end-of-input blank, not a separate W per row.
include P in
theorem initScanGrid3053(n T F:A.α):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i))
        (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0)∧
      ScanFrame3053 A P n T A.zero A.zero A.zero A.zero A.zero W∧
      (∀j,leP A j n→leP A (A.succ j) T→
        ScanFrame3053 A P n T (A.succ j) j (A.succ j) (oneA A) (A.succ j) W):=by
  let rank:=embedWord2973 A nativeRankMarked2981
  let B:=cellBase2965 A P q n T
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let ρ:=initEnv3053 A n B QB HB (A.succ T) rank
  obtain ⟨W,hlen,hh,hr⟩:=markedRowGrid2965 A P initScanD3053 scanRankD3053
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) ρ
  have hR:rankSize2965 A P q b=num M 476:=rankAreaI2997 A P
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hR]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) (rankSize2965 A P q b):=by
      rw [hR,show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    rw [hh _ hj',scanRankExact3053 A P]
    exact embedWordBit2973 A P _ _
  have hinit:∀off,ltP A off (width2965 A P q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) A.zero off) W↔
        ltP A off B∧freeCtlSpec3013 A P QB HB (A.succ T) A.zero A.zero A.zero off):=by
    intro off hoff
    rw [hr A.zero off (succ_pos A C T) hoff,initScanExact3053 A P n B QB HB (A.succ T) rank A.zero off]
    exact ⟨fun h=>h.elim (fun h=>h.2) (fun ⟨j,he,_⟩=>False.elim ((C).noZero j he.symm)),
      fun h=>Or.inl ⟨rfl,h⟩⟩
  refine ⟨W,hlen,staticInPackedW2989 A P W hlen' hbit,hbit,?_,?_,?_⟩
  · exact (initialExact3029 M q b n T codeW W F).mpr (initRule3045 A P n T W hinit)
  · intro off hoff
    exact (hinit off hoff).trans ⟨Or.inl,fun h=>h.elim id (fun ⟨p,hp,hp',_⟩=>False.elim (lt_not_le A C _ _ hp hp'))⟩
  · intro j hj hT off hoff
    rw [hr (A.succ j) off ((lt_succ_le A C _ _).mpr hT) hoff,
      initScanExact3053 A P n B QB HB (A.succ T) rank (A.succ j) off]
    constructor
    · rintro (⟨he,_⟩|⟨l,he,_,hf⟩)
      · exact False.elim ((C).noZero j he)
      · have heq:j=l:=(C).inj _ _ he
        exact heq.symm ▸ hf
    · exact fun hf=>Or.inr ⟨j,rfl,hj,hf⟩

#print axioms initScanGrid3053
end ATG.PAResearch.L2781
