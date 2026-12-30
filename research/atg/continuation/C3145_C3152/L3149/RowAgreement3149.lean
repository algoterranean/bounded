import SpliceFrame3045
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

def RowAgree3149(n T i U V:A.α):Prop:=
  ∀off,ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) U↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) V)

def RankAgree3149(U V:A.α):Prop:=
  ∀k,ltP A k (rankSize2965 A P q b)→((M).bit k U↔(M).bit k V)

include P in
theorem rankAgreeFixed3149(U V:A.α)
    (hU:∀j:Nat,j<476→((M).bit (num M j) U↔nativeRankMarked2981.getD j false=true))
    (hV:∀j:Nat,j<476→((M).bit (num M j) V↔nativeRankMarked2981.getD j false=true)):
    RankAgree3149 A P U V:=by
  intro k hk
  rw [rankAreaI2997 A P,numSucc2973 A P 475] at hk
  obtain ⟨j,hj,he⟩:=finiteIndex2973 A P k 475 ((lt_succ_le A C _ _).mp hk)
  rw [he]
  exact (hU j (by omega)).trans (hV j (by omega)).symm

-- Actual same-row frame equality entails full bounded physical row
-- agreement even for nonstandard row/time indices.
include P in
theorem sameFrameAgree3149(n T x i h s p cursor U V:A.α)
    (hU:RowFrame3021 A P q b n T x U i h s p cursor)
    (hV:RowFrame3021 A P q b n T x V i h s p cursor):
    RowAgree3149 A P n T i U V:=fun off hoff=>(hU off hoff).trans (hV off hoff).symm

include P in
theorem stateAgree3149(n T i U V s:A.α)(h:RowAgree3149 A P n T i U V)
    (hs:leP A s (sc M q)):
    (M).bit (stateAtI M q b n T i s) U↔(M).bit (stateAtI M q b n T i s) V:=by
  have hs':ltP A s (qSize2973 A P q):=by
    rw [qSize2973,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    rw [scEq3005 A P] at hs
    exact (lt_succ_le A C _ _).mpr hs
  have ho:=stateBelow2973 A P q n T s hs'
  have hb:ltP A s (width2965 A P q n T):=by rw [widthExact2965 A P];exact lt_le_trans A C _ _ _ ho (add_ge_left A _ _)
  rw [stateAddr2973 A P]
  exact h _ hb

include P in
theorem inputAgree3149(n T i U V a:A.α)(h:RowAgree3149 A P n T i U V)
    (ha:leP A a (sc M n)):
    (M).bit (inputAtI M q b n T i a) U↔(M).bit (inputAtI M q b n T i a) V:=by
  have ha':ltP A a (A.add n (num M 2)):=by
    rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    rw [scEq3005 A P] at ha
    exact (lt_succ_le A C _ _).mpr ha
  have ho:=inputBelow2973 A P q n T a ha'
  have hb:ltP A (A.add (qSize2973 A P q) a) (width2965 A P q n T):=by rw [widthExact2965 A P];exact lt_le_trans A C _ _ _ ho (add_ge_left A _ _)
  rw [inputAddr2973 A P]
  exact h _ hb

include P in
theorem headAgree3149(n T i U V j p:A.α)(h:RowAgree3149 A P n T i U V)
    (hj:ltP A j (num M 5))(hp:leP A p T):
    (M).bit (headAtI M q b n T i j p) U↔(M).bit (headAtI M q b n T i j p) V:=by
  have ho:ltP A (rowAddr2965 A (headBase2973 A P q n) (A.succ T) j p) (cellBase2965 A P q n T):=by
    change ltP A _ (A.add (headBase2973 A P q n) (A.mul (num M 5) (A.succ T)))
    exact rowAddrBound2965 A P _ _ _ _ _ hj ((lt_succ_le A C _ _).mpr hp)
  have hb:ltP A (rowAddr2965 A (headBase2973 A P q n) (A.succ T) j p) (width2965 A P q n T):=by
    rw [widthExact2965 A P];exact lt_le_trans A C _ _ _ ho (add_ge_left A _ _)
  rw [anyHeadAddr2989 A P]
  exact h _ hb

include P in
theorem cellAgree3149(n T i U V j p:A.α)(h:RowAgree3149 A P n T i U V)
    (hj:ltP A j (num M 5))(hp:leP A p T):
    ((M).bit (cellAtI M q b n T i j p) U↔(M).bit (cellAtI M q b n T i j p) V)∧
    ((M).bit (sc M (cellAtI M q b n T i j p)) U↔(M).bit (sc M (cellAtI M q b n T i j p)) V):=by
  have hk:=cellIndexBound2973 A P T j p hj hp
  have ho(r:A.α)(hr:r=A.zero∨r=oneA A):
      ltP A (A.add (cellBase2965 A P q n T) (prependBit A (cellIndex2973 A T j p) r)) (width2965 A P q n T):=by
    rw [widthExact2965 A P]
    exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T _ r hk hr)
  constructor
  · rw [allCellAddr2973 A P];exact h _ (ho A.zero (Or.inl rfl))
  · rw [allCellAddrLow2973 A P];exact h _ (ho (oneA A) (Or.inr rfl))

include P in
theorem rankBitAgree3149(U V s j:A.α)(h:RankAgree3149 A P U V)
    (hs:leP A s (sc M q))(hj:ltP A j b):
    (M).bit (A.add (A.mul s b) j) U↔(M).bit (A.add (A.mul s b) j) V:=by
  have hs':ltP A s (A.add q (num M 2)):=by
    rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    rw [scEq3005 A P] at hs
    exact (lt_succ_le A C _ _).mpr hs
  have hb:=rowAddrBound2965 A P A.zero b (A.add q (num M 2)) s j hs' hj
  unfold rowAddr2965 at hb
  rw [zero_add A C,zero_add A C] at hb
  exact h _ hb

include P in
theorem cellPairAgree3149(n T i U V j p a:A.α)(h:RowAgree3149 A P n T i U V)
    (hj:ltP A j (num M 5))(hp:leP A p T):
    pairAtI M U (cellAtI M q b n T i j p) a↔pairAtI M V (cellAtI M q b n T i j p) a:=by
  obtain ⟨h0,h1⟩:=cellAgree3149 A P n T i U V j p h hj hp
  unfold pairAtI
  rw [h0,h1]

#print axioms rankAgreeFixed3149
#print axioms sameFrameAgree3149
#print axioms stateAgree3149
#print axioms inputAgree3149
#print axioms headAgree3149
#print axioms cellAgree3149
#print axioms rankBitAgree3149
#print axioms cellPairAgree3149
end ATG.PAResearch.L2781
