import InitEOF3125
import DelimRun3125
import ResetGrid3061
import ResetStep3061
import SpliceFrame3045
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
local notation "τ" => parserTime3093 A P
local notation "codeW" => embedWord2973 A nativeWord

-- Compose actual reset state3 and next assignment parser at the exact
-- end input origin move, not a reset to a new independent word.
include P in
theorem resetNext3141(F N x u v T start head W0:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hn:leP A (A.mul three N) T)(hh:leP A head (A.succ (A.mul three N)))
    (hroom:leP A (A.add start (A.succ head)) T)
    (hrank0:∀j:Nat,j<476→((M).bit (num M j) W0↔nativeRankMarked2981.getD j false=true)):
    let n:=A.mul three N
    let R:=A.add start (A.succ head)
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      (∀i y h s p cursor,leP A i T→ltP A i start→
        RowFrame3021 A P q b n T y W0 i h s p cursor→RowFrame3021 A P q b n T y W i h s p cursor)∧
      (∀k,leP A k head→Eval M (stepEnvI M q b n T (A.add start k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      RowFrame3021 A P q b n T x W start head (num M 3) A.zero A.zero∧
      PackedFullFrames3125 A P F N x u v T R W:=by
  dsimp only
  let n:=A.mul three N
  let R:=A.add start (A.succ head)
  obtain ⟨W1,_,_,hr1,hreset,hend⟩:=resetGrid3061 A P n T x start head
  obtain ⟨W2,_,_,hframe⟩:=fullOwnersPacked3117 A P F N x u v T R hcount
  obtain ⟨W12,_,_,hr12,hpre12,hpost12⟩:=spliceFrames3045 A P n T R W1 W2 hr1
  obtain ⟨W,_,hst,hrank,hpre,hpost⟩:=spliceFrames3045 A P n T start W0 W12 hrank0
  have hreset'(k p:A.α)(hk:leP A k head)(he:A.add k p=head):
      RowFrame3021 A P q b n T x W (A.add start k) p (num M 3) A.zero A.zero:=by
    have hlt:ltP A (A.add start k) R:=add_lt_mono_left A C _ _ start ((lt_succ_le A C _ _).mpr hk)
    have ht:leP A (A.add start k) T:=lt_le A _ _ (lt_le_trans A C _ _ _ hlt hroom)
    exact hpost _ _ _ _ _ _ ht (add_ge_left A _ _) (hpre12 _ _ _ _ _ _ ht hlt (hreset k p ht he))
  have next:PackedFullFrames3125 A P F N x u v T R W:=by
    intro row p s h ht ho
    exact hpost _ _ _ _ _ _ ht (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
      (hpost12 _ _ _ _ _ _ ht (add_ge_left A _ _) (hframe row p s h ht ho))
  have fstart:=hreset' A.zero head (zero_le A C _) (zero_add A C _)
  rw [(C).add0] at fstart
  refine ⟨W,hst,hrank,hpre,?_,fstart,next⟩
  intro k hk
  rcases (le_lt_or_eq A C _ _).mp hk with hlt|he
  · have hc:=hlt
    obtain ⟨p,hkp⟩:=hc
    have he':A.add (A.succ k) p=head:=by rw [succ_add A C,←(C).addS];exact hkp
    have hp:leP A p n:=by
      have hp':leP A (A.succ p) head:=hkp ▸ add_ge_right A C _ _
      have hp'':leP A (A.succ p) (A.succ n):=le_trans A C _ _ _ hp' hh
      obtain ⟨d,hd⟩:=hp''
      exact ⟨d,(C).inj _ _ (by rwa [succ_add A C] at hd)⟩
    have f0:=hreset' k (A.succ p) hk hkp
    have f1:=hreset' (A.succ k) p ((succ_le_lt A C _ _).mpr hlt) he'
    exact resetLeft3061 A P n T x (A.add start k) p W F hn hp hrank f0 (by rw [shiftedSucc2989 A P];exact f1)
  · subst k
    have f0:=hreset' head A.zero (le_refl A C _) ((C).add0 _)
    have f1:=next A.zero A.zero (num M (base 0)) (oneA A)
      (by rw [(C).add0];exact hroom) (initialOwner3125 A P F N x u v hg hcount)
    rw [(C).add0] at f1
    exact resetExit3061 A P n T x (A.add start head) W F hn hrank f0 (by rw [shiftedSucc2989 A P];exact f1)

#print axioms resetNext3141
end ATG.PAResearch.L2781
