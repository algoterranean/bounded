import EndpointOwner3125
import PreludeSplice3085
import ParserEnd3061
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

include P in
theorem initialOwner3125(F N x u v:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    fullOwnerRel3117 A P A.zero (num M (base 0)) (oneA A) A.zero F N x u v:=by
  have hz:τ u v A.zero=A.zero:=by
    unfold parserTime3093
    rw [hcount.1,(C).mul0,(C).add0]
  by_cases h:N=A.zero
  · subst N
    refine Or.inr (Or.inr ⟨A.zero,hz.symm,true,false,by simp,rfl,?_,rfl,rfl⟩)
    rw [(C).mul0];rfl
  · obtain ⟨L,hc,_⟩:=firstClause3125 A P F N hg h
    have hh:=openingOwner3125 A P F N x u v A.zero L true hc (by simp)
    rw [hz,(C).mul0] at hh
    exact hh

-- Compose the actual original initialization with the global parser
-- candidate graph in a single marked physical word. Reachability
-- of post-failed-clause owners is not asserted.
include P in
theorem preludeFull3125(F N x u v T:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (ht:leP A (parserStart3085 A (A.mul three N)) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      PreludeFrames3085 A P (A.mul three N) T x W∧
      ∀row p s h,leP A (A.add (parserStart3085 A (A.mul three N)) row) T→fullOwnerRel3117 A P p s h row F N x u v→
        RowFrame3021 A P q b (A.mul three N) T x W (A.add (parserStart3085 A (A.mul three N)) row) h s p A.zero:=by
  let n:=A.mul three N
  let origin:=parserStart3085 A n
  obtain ⟨W1,_,_,hframe⟩:=fullOwnersPacked3117 A P F N x u v T origin hc
  have h0:leP A (A.add origin A.zero) T:=by rw [(C).add0];exact ht
  have f0:=hframe _ _ _ _ h0 (initialOwner3125 A P F N x u v hg hc)
  rw [(C).add0] at f0
  obtain ⟨W,hst,hrank,hpre,hpost⟩:=splicePreludeFrames3085 A P n T x F W1 ht f0
  exact ⟨W,hst,hrank,hpre,fun row p s h ht ho=>hpost _ _ _ _ _ _ ht (add_ge_left A _ _) (hframe row p s h ht ho)⟩

-- Actual EOF transition on this graph, independent of whether the
-- earlier path was reachable. First-failure guard comes separately.
include P in
theorem eofRun3125(F N x u v T origin W:A.α)(first:Bool)
    (hf:first=true↔N=A.zero)
    (hframe:∀row p s h,leP A (A.add origin row) T→fullOwnerRel3117 A P p s h row F N x u v→
      RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero)
    (ht:leP A (A.add origin (A.succ (τ u v N))) T)
    (hn:leP A (A.mul three N) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true)):
    Eval M (stepEnvI M q b (A.mul three N) T (A.add origin (τ u v N)) A.zero)
      (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  let m:=if first then 0 else 1
  have hm:m<2:=by cases first <;> decide
  have ht0:leP A (A.add origin (τ u v N)) T:=le_trans A C _ _ _
    (add_mono_left A C _ _ origin (lt_le A _ _ (lt_self_succ A C _))) ht
  have f0:=hframe _ _ _ _ ht0 (Or.inr (Or.inr ⟨_,rfl,first,false,hf,rfl,rfl,rfl,rfl⟩))
  have f1:=hframe _ _ _ _ ht (Or.inr (Or.inr ⟨_,rfl,first,true,hf,rfl,rfl,rfl,rfl⟩))
  rw [(C).addS,←scEq3005 A P] at f1
  have hr:=rewindOrigin3029 A P (A.mul three N) T x (A.add origin (τ u v N)) W
    (frameTape3021 A P q b (A.mul three N) T x W _ _ _ _ _ f0)
  exact parserEndStep3061 A P (A.mul three N) T x _ A.zero A.zero W F m 0 (by omega) (by decide) hn
    (zero_le A C _) hrank f0 (by rw [if_pos hm];exact f1) hr

#print axioms initialOwner3125
#print axioms preludeFull3125
#print axioms eofRun3125
end ATG.PAResearch.L2781
