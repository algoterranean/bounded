import PackedWork3245
import FieldOffsets3245
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
structure PackedFields3245(q b n T srcI target W V s h oa ob na nb wa wb:A.α):Prop where
  len:(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))
  rank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)
  keep:∀i off,leP A i T→i≠target→ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) V↔
      (M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W)
  state:∀j,leP A j (sc M q)→((M).bit (stateAtI M q b n T target j) V↔j=s)
  input:∀j,leP A j (sc M n)→((M).bit (inputAtI M q b n T target j) V↔j=h)
  head:∀j p,ltP A j (num M 5)→leP A p T→
      ((M).bit (headAtI M q b n T target j p) V↔p=beta E na nb j)
  cell:∀j p r,ltP A j (num M 5)→leP A p T→(r=A.zero∨r=oneA A)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) target
        (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j p r)) V↔
      ((p=beta E oa ob j∧WriteBitI3245 A P r (beta E wa wb j))∨
       (p≠beta E oa ob j∧(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) srcI
         (cellOff3245 A P (cellBase2965 A P q n T) (A.succ T) j p r)) W)))
include P in
theorem packedFields3245(q b n T srcI target W s h oa ob na nb wa wb:A.α)
    (ht:leP A target T)(hs:leP A s (sc M q))(hh:leP A h (sc M n)):
    ∃V,PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb:=by
  let base:=rankSize2965 A P q b
  let width:=width2965 A P q n T
  let HB:=headBase2973 A P q n
  let CB:=cellBase2965 A P q n T
  let QS:=qSize2973 A P q
  obtain ⟨V,hV,hRank,hRows⟩:=packedFullRow3245 A P q b n T srcI target W s h oa ob na nb wa wb
  have raw(off:A.α)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width target off) V↔FullRowRel3245 A P off q n T srcI W s h oa ob na nb wa wb base width:=by
    simpa using hRows target off ht hoff
  have keep(i off:A.α)(hi:leP A i T)(hne:i≠target)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width i off) V↔(M).bit (rowAddr2965 A base width i off) W:=by
    simpa [hne] using hRows i off hi hoff
  have hsb:ltP A s HB:=stateOffBelow3245 A P q n T s hs
  have hhb:ltP A (A.add QS h) HB:=inputOffBelow3245 A P q n T h hh
  have hHW:leP A HB width:=by
    unfold width;rw [widthExact2965 A P];exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)
  have hc:CB=A.add HB (A.mul (num M 5) (A.succ T)):=rfl
  have work(off:A.α)(ho:ltP A off width)(hhb':leP A HB off):
      (M).bit (rowAddr2965 A base width target off) V↔WorkRel3245 A P off HB CB (A.succ T) base width srcI W oa ob na nb wa wb:=by
    rw [raw off ho]
    unfold FullRowRel3245
    change (off=s∨off=A.add QS h∨(leP A HB off∧WorkRel3245 A P off HB CB (A.succ T) base width srcI W oa ob na nb wa wb))↔_
    have hno:off≠s:=fun he=>lt_not_le A C _ _ hsb (he ▸ hhb')
    have hno':off≠A.add QS h:=fun he=>lt_not_le A C _ _ hhb (he ▸ hhb')
    simp [hno,hno',hhb']
  refine ⟨V,hV,hRank,keep,?_,?_,?_,?_⟩
  · intro j hj
    rw [stateAddr2973 A P,raw j (lt_le_trans A C _ _ _ (stateOffBelow3245 A P q n T j hj) hHW)]
    unfold FullRowRel3245
    have hjQ:ltP A j QS:=by dsimp [QS];rw [qSizeSucc3245 A P];exact (lt_succ_le A C _ _).mpr hj
    change (j=s∨j=A.add QS h∨(leP A HB j∧WorkRel3245 A P j HB CB (A.succ T) base width srcI W oa ob na nb wa wb))↔_
    have hno:j≠A.add QS h:=fun he=>lt_not_le A C _ _ hjQ (he.symm ▸ add_ge_left A QS h)
    have hno':¬leP A HB j:=fun hle=>lt_not_le A C _ _ (stateOffBelow3245 A P q n T j hj) hle
    simp [hno,hno']
  · intro j hj
    rw [inputAddr2973 A P,raw _ (lt_le_trans A C _ _ _ (inputOffBelow3245 A P q n T j hj) hHW)]
    unfold FullRowRel3245
    have hsq:ltP A s QS:=by dsimp [QS];rw [qSizeSucc3245 A P];exact (lt_succ_le A C _ _).mpr hs
    change (A.add QS j=s∨A.add QS j=A.add QS h∨(leP A HB (A.add QS j)∧WorkRel3245 A P (A.add QS j) HB CB (A.succ T) base width srcI W oa ob na nb wa wb))↔_
    have hno:A.add QS j≠s:=fun he=>lt_not_le A C _ _ hsq (he ▸ add_ge_left A QS j)
    have hno':¬leP A HB (A.add QS j):=fun hle=>lt_not_le A C _ _ (inputOffBelow3245 A P q n T j hj) hle
    simp [hno,hno']
    exact ⟨fun he=>add_cancel_left A C _ _ _ he,fun he=>congrArg (A.add QS) he⟩
  · intro j p hj hp
    rw [headAddress3245 A P,work _ (headOffBound3245 A P q n T j p hj hp) (add_ge_left A _ _)]
    exact workHeadOffset3245 A P HB CB (A.succ T) base width srcI W oa ob na nb wa wb j p hc hj ((lt_succ_le A C _ _).mpr hp)
  · intro j p r hj hp hr
    have hge:leP A HB (cellOff3245 A P CB (A.succ T) j p r):=
      le_trans A C _ _ _ (hc.symm ▸ add_ge_left A _ _) (add_ge_left A _ _)
    rw [work _ (cellOffBound3245 A P q n T j p r hj hp hr) hge]
    have hr':ltP A r (num M 2):=by
      rw [numTwo2965 A P];rcases hr with rfl|rfl
      · exact succ_pos A C _
      · exact lt_self_succ A C _
    exact workCellOffset3245 A P HB CB (A.succ T) base width srcI W oa ob na nb wa wb j p r hc hj ((lt_succ_le A C _ _).mpr hp) hr'
#print axioms packedFields3245
end ATG.PAResearch.L3245
