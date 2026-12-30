import DynamicSplice3149
import GoodJoin3181
import CarryGood3181
import ResetNext3141
import DynamicReset3149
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

-- Strengthening of resetNext3141: ALL prior native dynStep transitions
-- are preserved, including the transition into state3 at the matching
-- reset-start boundary. This is the required second splice theorem.
include P in
theorem dynamicReset3189(F N x u v T start head W0:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hn:leP A (A.mul three N) T)(hh:leP A head (A.succ (A.mul three N)))
    (hroom:leP A (A.add start (A.succ head)) T)
    (hGood:GoodPrefix3181 A P (A.mul three N) T start W0)
    (hstart:RowFrame3021 A P q b (A.mul three N) T x W0 start head (num M 3) A.zero A.zero)
    (hrank0:∀j:Nat,j<476→((M).bit (num M j) W0↔nativeRankMarked2981.getD j false=true)):
    let n:=A.mul three N
    let R:=A.add start (A.succ head)
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))∧
      (∀i,leP A i T→ltP A i start→RowAgree3149 A P n T i W0 W)∧
      (∀i,ltP A i T→ltP A i start→
        (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W0 F) (dynStep .decision (free 4) 0)↔
         Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)))∧
      (∀k,leP A k head→Eval M (stepEnvI M q b n T (A.add start k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      GoodPrefix3181 A P n T R W∧
      RowFrame3021 A P q b n T x W start head (num M 3) A.zero A.zero∧
      PackedFullFrames3125 A P F N x u v T R W:=by
  dsimp only
  let n:=A.mul three N
  let R:=A.add start (A.succ head)
  obtain ⟨W1,_,_,hr1,hreset,hend⟩:=resetGrid3061 A P n T x start head
  obtain ⟨W2,_,hr2,hframe⟩:=fullOwnersPacked3117 A P F N x u v T R hcount
  have fend:=hend (A.succ head) hroom (lt_self_succ A C _)
  have fnext:=hframe A.zero A.zero (num M (base 0)) (oneA A)
    (by rw [(C).add0];exact hroom) (initialOwner3125 A P F N x u v hg hcount)
  rw [(C).add0] at fnext
  have hshared:=sameFrameAgree3149 A P n T x R (oneA A) (num M (base 0)) A.zero A.zero W1 W2 fend fnext
  obtain ⟨W12,_,hr12,hpre12,hpost12,_,_⟩:=dynamicSplice3149 A P n T R W1 W2 F hr1 hr2 hshared
  have hst:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) hroom
  have hlt:ltP A start R:=by dsimp [R];rw [(C).addS];exact (lt_succ_le A C _ _).mpr (add_ge_left A _ _) -- corrected below
  have f0:=hreset A.zero head (by rw [(C).add0];exact hst) (zero_add A C _)
  rw [(C).add0] at f0
  have f12:=rowFrameTransfer3149 A P n T start x head (num M 3) A.zero A.zero W1 W12 (hpre12 start hst hlt) f0
  have hshared':RowAgree3149 A P n T start W0 W12:=sameFrameAgree3149 A P n T x start head (num M 3) A.zero A.zero W0 W12 hstart f12
  obtain ⟨W,hstat,hrank,hpre,hpost,hdy,_⟩:=dynamicSplice3149 A P n T start W0 W12 F hrank0 hr12 hshared'
  have hreset'(k p:A.α)(hk:leP A k head)(he:A.add k p=head):
      RowFrame3021 A P q b n T x W (A.add start k) p (num M 3) A.zero A.zero:=by
    have hlt:ltP A (A.add start k) R:=add_lt_mono_left A C _ _ start ((lt_succ_le A C _ _).mpr hk)
    have ht:leP A (A.add start k) T:=lt_le A _ _ (lt_le_trans A C _ _ _ hlt hroom)
    have f:=rowFrameTransfer3149 A P n T _ x p (num M 3) A.zero A.zero W1 W12 (hpre12 _ ht hlt) (hreset k p ht he)
    exact rowFrameTransfer3149 A P n T _ x p (num M 3) A.zero A.zero W12 W (hpost _ ht (add_ge_left A _ _)) f
  have next:PackedFullFrames3125 A P F N x u v T R W:=by
    intro row p s h ht ho
    have f:=rowFrameTransfer3149 A P n T _ x h s p A.zero W2 W12 (hpost12 _ ht (add_ge_left A _ _)) (hframe row p s h ht ho)
    exact rowFrameTransfer3149 A P n T _ x h s p A.zero W12 W (hpost _ ht (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))) f
  have fstart:=hreset' A.zero head (zero_le A C _) (zero_add A C _)
  rw [(C).add0] at fstart
  have old:=goodTransfer3181 A P n T start start W0 W (le_refl A C _) hst hGood hpre
  have good:GoodPrefix3181 A P n T R W:=goodAppend3181 A P n T start (A.succ head) W old (fun k hk=>by
    obtain ⟨p,hkp⟩:=(lt_succ_le A C _ _).mp hk
    have hp:leP A p (A.succ n):=le_trans A C _ _ _ (hkp ▸ add_ge_right A C _ _) hh
    have ht:=le_trans A C _ _ _ (add_mono_left A C _ _ start (lt_le A _ _ hk)) hroom
    exact resetGood3181 A P n T x W start k p hp ht hn (hreset' k p ⟨p,hkp⟩ hkp))
  refine ⟨W,hstat,hrank,hpre,hdy,?_,good,fstart,next⟩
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
    have f1:=next A.zero A.zero (num M (base 0)) (oneA A) (by rw [(C).add0];exact hroom)
      (initialOwner3125 A P F N x u v hg hcount)
    rw [(C).add0] at f1
    exact resetExit3061 A P n T x (A.add start head) W F hn hrank f0 (by rw [shiftedSucc2989 A P];exact f1)

#print axioms dynamicReset3189
end ATG.PAResearch.L2781
