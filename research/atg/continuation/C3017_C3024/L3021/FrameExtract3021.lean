import PieceFormula3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Exact bits for one physical row with independent state/head/cursor.
def RowFrame3021(q b n T x W row h s head cursor:A.α):Prop:=
  ∀off,ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row off) W↔
      frameSpec3021 A P n x (cellBase2965 A P q n T) (qSize2973 A P q) (headBase2973 A P q n)
        (A.succ T) h s head cursor off)

include P in
theorem frameTape3021(q b n T x W row h s head cursor:A.α)
    (hW:RowFrame3021 A P q b n T x W row h s head cursor):
    linkedTape2957 A P q b n T row x cursor W:=by
  intro p hp
  change leP A p T at hp
  let B:=cellBase2965 A P q n T
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row
      (A.add B (prependBit A p r))) W↔tapeBitSpec2949 A P x n cursor (prependBit A p r)):=by
    let off:=A.add B (prependBit A p r)
    have hoff:ltP A off (width2965 A P q n T):=by
      rw [widthExact2965 A P]
      exact add_lt_mono_left A C _ _ B (tapeOffsetBound2965 A P T p r hp hr)
    rw [hW off hoff,frameSpec3021]
    constructor
    · rintro (hc|⟨u,he,hu⟩)
      · exact False.elim (lt_not_le A C _ _ hc.1 (add_ge_left A B _))
      · have heq:prependBit A p r=u:=add_cancel_left A C _ _ _ he
        exact heq.symm ▸ hu
    · intro hu;exact Or.inr ⟨prependBit A p r,rfl,hu⟩
  exact ⟨(physicalAddr2965 A P q b n T row p).symm ▸ hh A.zero (Or.inl rfl),
    (physicalAddrLow2965 A P q b n T row p).symm ▸ hh (oneA A) (Or.inr rfl)⟩

include P in
theorem frameCtl3021(q b n T x W row h s head cursor off:A.α)
    (hoff:ltP A off (cellBase2965 A P q n T))
    (hW:RowFrame3021 A P q b n T x W row h s head cursor):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row off) W↔
      freeCtlSpec3013 A P (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s head off):=by
  have hoff':ltP A off (width2965 A P q n T):=by
    rw [widthExact2965 A P]
    exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
  rw [hW off hoff',frameSpec3021]
  constructor
  · rintro (hc|⟨u,he,_⟩)
    · exact hc.2
    · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A _ u))
  · exact fun hf=>Or.inl ⟨hoff,hf⟩

include P in
theorem frameBlank3021(q b n T x W row h s head cursor j p:A.α)
    (hn:leP A n T)(hj0:ltP A A.zero j)(hj5:ltP A j (num M 5))(hp:leP A p T)
    (hW:RowFrame3021 A P q b n T x W row h s head cursor):
    pairAtI M W (cellAtI M q b n T row j p) A.zero:=by
  let k:=cellIndex2973 A T j p
  let B:=cellBase2965 A P q n T
  have hk:ltP A k (A.mul (num M 5) (A.succ T)):=cellIndexBound2973 A P T j p hj5 hp
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
      ¬(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row
        (A.add B (prependBit A k r))) W:=by
    let off:=A.add B (prependBit A k r)
    have hoff:ltP A off (width2965 A P q n T):=by
      rw [widthExact2965 A P]
      exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T k r hk hr)
    rw [hW off hoff,frameSpec3021]
    rintro (hc|⟨u,he,hu⟩)
    · exact lt_not_le A C _ _ hc.1 (add_ge_left A B _)
    · have heq:prependBit A k r=u:=add_cancel_left A C _ _ _ he
      exact otherSpecBlank2973 A P x n T cursor j p r hn hj0 hr (heq.symm ▸ hu)
  exact Or.inl ⟨rfl,by rw [allCellAddr2973 A P];exact hh A.zero (Or.inl rfl),
    by rw [allCellAddrLow2973 A P];exact hh (oneA A) (Or.inr rfl)⟩

include P in
theorem frameOneHot3021(q b n T x W h s row head cursor:A.α)
    (hs:ltP A s (qSize2973 A P q))(hh:ltP A h (A.add n (num M 2)))
    (hk:leP A head T)
    (hW:RowFrame3021 A P q b n T x W row h s head cursor):
    (∀a,ltP A a (qSize2973 A P q)→((M).bit (stateAtI M q b n T row a) W↔a=s))∧
    (∀a,ltP A a (A.add n (num M 2))→((M).bit (inputAtI M q b n T row a) W↔a=h))∧
    (∀j p,ltP A j (num M 5)→leP A p T→
      ((M).bit (headAtI M q b n T row j p) W↔
        (j=A.zero∧p=head)∨(ltP A A.zero j∧p=A.zero))):=by
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  have hbase:leP A QB HB:=add_ge_left A _ _
  have hkT:ltP A head (A.succ T):=(lt_succ_le A C _ _).mpr hk
  have hhb:ltP A (A.add QB h) HB:=add_lt_mono_left A C _ _ QB hh
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [stateAddr2973 A P,frameCtl3021 A P _ _ _ _ _ _ _ _ _ _ _ _ (stateBelow2973 A P q n T a ha) hW]
    exact freeStateCtl3013 A P QB HB _ _ _ _ _ hbase ha
  · intro a ha
    rw [inputAddr2973 A P,frameCtl3021 A P _ _ _ _ _ _ _ _ _ _ _ _ (inputBelow2973 A P q n T a ha) hW]
    rw [freeInputCtl3013 A P QB HB _ _ _ _ _ hs (add_ge_left A _ _)
      (add_lt_mono_left A C _ _ QB ha)]
    exact ⟨fun he=>add_cancel_left A C _ _ _ he,
      fun he=>congrArg (A.add QB) he⟩
  · intro j p hj hp
    let off:=rowAddr2965 A HB (A.succ T) j p
    have hoff:ltP A off (cellBase2965 A P q n T):=by
      change ltP A off (A.add HB (A.mul (num M 5) (A.succ T)))
      exact rowAddrBound2965 A P _ _ _ _ _ hj ((lt_succ_le A C _ _).mpr hp)
    rw [anyHeadAddr2989 A P,frameCtl3021 A P _ _ _ _ _ _ _ _ _ _ _ _ hoff hW]
    exact freeHeadCtl3013 A P QB HB _ _ _ _ _ _ hbase hs hhb hkT
      ((lt_succ_le A C _ _).mpr hp) hj (succ_pos A C _)

#print axioms frameOneHot3021
#print axioms frameTape3021
#print axioms frameCtl3021
#print axioms frameBlank3021
end ATG.PAResearch.L2781
