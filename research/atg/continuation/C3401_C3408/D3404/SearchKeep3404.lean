import SearchStatic3404
import WorkOffsets3404
namespace ATG.PAResearch.D3404
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem cellLowSearch3404(q b n T i j p:A.α):
    sc M (sCellAt M q b n T i j p)=rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i
     (cellOff3404 A P (sCellBase M q n T) (sc M T) j p (oneA A)):=by
  unfold sCellAt sRowBase rankSize2965 cellOff3404 rowAddr2965 sc
  change A.add (A.add _ (A.add _ _)) (oneA A)=A.add _ (A.add _ (A.add _ (oneA A)))
  rw [add_assoc A C,add_assoc A C]
  rfl
include P in
theorem cellHighSearch3404(q b n T i j p:A.α):
    sCellAt M q b n T i j p=rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i
     (cellOff3404 A P (sCellBase M q n T) (sc M T) j p A.zero):=by
  unfold sCellAt sRowBase rankSize2965 cellOff3404 rowAddr2965
  rw [(C).add0]
  rfl
include P in
theorem searchHeadBound3404(q n T j p:A.α)(hj:ltP A j (num M 2))(hp:leP A p T):
    ltP A (headOff3404 A (sHeadBase M q n) (sc M T) j p) (sCellBase M q n T):=by
  exact offsetHeadBound3404 A P _ _ _ _ hj (by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
include P in
theorem searchCellBound3404(q n T j p r:A.α)(hj:ltP A j (num M 2))(hp:leP A p T)(hr:ltP A r (num M 2)):
    ltP A (cellOff3404 A P (sCellBase M q n T) (sc M T) j p r) (sOutBase M q n T):=by
  let Z:=sc M T
  have hp':ltP A p Z:=by unfold Z;rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp
  have h1:=rowAddrBound2965 A P A.zero Z (num M 2) j p hj hp'
  unfold rowAddr2965 at h1
  rw [zero_add A C,zero_add A C] at h1
  have h2:=rowAddrBound2965 A P A.zero (num M 2) (A.mul (num M 2) Z) (A.add (A.mul j Z) p) r h1 hr
  unfold rowAddr2965 at h2
  rw [zero_add A C,zero_add A C,mul_comm A C (A.add (A.mul j Z) p) (num M 2),mul_comm A C (A.mul (num M 2) Z) (num M 2),←mul_assoc A C,←numMul2981 A P] at h2
  exact add_lt_mono_left A C _ _ _ h2

include P in
theorem searchStateBound3404(q n T j:A.α)(hj:leP A j (sc M q)):
    ltP A j (sRowSize M q n T):=by
  have h:=stateOffBelow3245 A P q n T j hj
  exact lt_le_trans A C _ _ _ h (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)))
include P in
theorem searchInputBound3404(q n T j:A.α)(hj:leP A j (sc M n)):
    ltP A (A.add (A.add q (num M 2)) j) (sRowSize M q n T):=by
  have h:=inputOffBelow3245 A P q n T j hj
  exact lt_le_trans A C _ _ _ h (le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)))
include P in
theorem searchOutLenBound3404(q n T j:A.α)(hj:leP A j T):
    ltP A (A.add (sOutBase M q n T) j) (sRowSize M q n T):=by
  have h:ltP A j (sc M T):=by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hj
  have hz:leP A (sc M T) (A.mul (num M 2) (sc M T)):=by
    rw [numTwo2965 A P,two_mul A C]
    exact add_ge_left A _ _
  exact add_lt_mono_left A C _ _ _ (lt_le_trans A C _ _ _ h hz)
include P in
theorem searchOutBitBound3404(q n T j:A.α)(hj:leP A j T):
    ltP A (A.add (sOutBase M q n T) (A.add (sc M T) j)) (sRowSize M q n T):=by
  have h:ltP A j (sc M T):=by rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hj
  have hz:A.add (sc M T) (sc M T)=A.mul (num M 2) (sc M T):=by
    rw [numTwo2965 A P,two_mul A C]
  have hb:ltP A (A.add (sc M T) j) (A.mul (num M 2) (sc M T)):=hz ▸ add_lt_mono_left A C _ _ _ h
  exact add_lt_mono_left A C _ _ _ hb

structure SearchKeep3404(q b n T target W V:A.α):Prop where
  rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)
  row:∀i off,leP A i T→i≠target→ltP A off (sRowSize M q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i off) V↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i off) W)

-- All actual search row fields, preserving the output bits as well.
structure SearchSame3404(q b n T i k W V:A.α):Prop where
 state:∀j,leP A j (sc M q)→((M).bit (sStateAt M q b n T k j) V↔(M).bit (sStateAt M q b n T i j) W)
 input:∀j,leP A j (sc M n)→((M).bit (sInputAt M q b n T k j) V↔(M).bit (sInputAt M q b n T i j) W)
 head:∀j p,ltP A j (num M 2)→leP A p T→((M).bit (sHeadAt M q b n T k j p) V↔(M).bit (sHeadAt M q b n T i j p) W)
 cell:∀j p,ltP A j (num M 2)→leP A p T→
  ((M).bit (sCellAt M q b n T k j p) V↔(M).bit (sCellAt M q b n T i j p) W)∧
  ((M).bit (sc M (sCellAt M q b n T k j p)) V↔(M).bit (sc M (sCellAt M q b n T i j p)) W)
 len:∀j,leP A j T→((M).bit (sOutLen M q b n T k j) V↔(M).bit (sOutLen M q b n T i j) W)
 out:∀j,leP A j T→((M).bit (sOutBit M q b n T k j) V↔(M).bit (sOutBit M q b n T i j) W)
include P in
theorem searchSame3404(q b n T i k W V:A.α)
  (h:∀off,ltP A off (sRowSize M q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) k off) V↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i off) W)):
  SearchSame3404 A P q b n T i k W V:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj;exact h j (searchStateBound3404 A P q n T j hj)
  · intro j hj;exact h _ (searchInputBound3404 A P q n T j hj)
  · intro j p hj hp
    exact h _ (lt_le_trans A C _ _ _ (searchHeadBound3404 A P q n T j p hj hp) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)))
  · intro j p hj hp
    constructor
    · rw [cellHighSearch3404 A P,cellHighSearch3404 A P]
      apply h _ (lt_le_trans A C _ _ _ (searchCellBound3404 A P q n T j p _ hj hp ?_) (add_ge_left A _ _))
      rw [numTwo2965 A P];exact succ_pos A C _
    · rw [cellLowSearch3404 A P,cellLowSearch3404 A P]
      apply h _ (lt_le_trans A C _ _ _ (searchCellBound3404 A P q n T j p _ hj hp ?_) (add_ge_left A _ _))
      rw [numTwo2965 A P];exact lt_self_succ A C _
  · intro j hj;exact h _ (searchOutLenBound3404 A P q n T j hj)
  · intro j hj;exact h _ (searchOutBitBound3404 A P q n T j hj)
#print axioms cellLowSearch3404
#print axioms cellHighSearch3404
#print axioms searchCellBound3404
#print axioms searchSame3404
end ATG.PAResearch.D3404
