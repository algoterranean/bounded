import InitScanFormula3053
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

-- A concrete initialization row with independent allocated tape length
-- j, state/input/head arbitrary. Actual layout uses whole input n.
def ScanFrame3053(n T row j h s hd W:A.α):Prop:=
  ∀off,ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row off) W↔
      (ltP A off (cellBase2965 A P q n T)∧freeCtlSpec3013 A P (qSize2973 A P q)
        (headBase2973 A P q n) (A.succ T) h s hd off)∨
      scanTapeSpec3053 A (cellBase2965 A P q n T) j off)

include P in
theorem scanFrameCtl3053(n T row j h s hd W off:A.α)
    (hoff:ltP A off (cellBase2965 A P q n T))(hf:ScanFrame3053 A P n T row j h s hd W):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row off) W↔
      freeCtlSpec3013 A P (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s hd off):=by
  have hlt:ltP A off (width2965 A P q n T):=by
    rw [widthExact2965 A P];exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
  rw [hf off hlt]
  constructor
  · rintro (hc|⟨p,_,_,he⟩)
    · exact hc.2
    · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A _ _))
  · exact fun h=>Or.inl ⟨hoff,h⟩

-- Exact physical false-cell slot iff 0<p<=j and low bit. No true
-- trit bits or data copied from input; actual quotient/remainder unique.
include P in
theorem scanTapeSlot3053(B j p r:A.α)(hr:r=A.zero∨r=oneA A):
    scanTapeSpec3053 A B j (A.add B (prependBit A p r))↔
      ltP A A.zero p∧leP A p j∧r=oneA A:=by
  constructor
  · rintro ⟨u,hu0,hu,he⟩
    have he':prependBit A p r=prependBit A u (oneA A):=add_cancel_left A C _ _ _ he
    have h0:=prepend_graph A P p r hr
    have h1:=prepend_graph A P u (oneA A) (Or.inr rfl)
    rw [he'] at h0
    obtain ⟨hp,hr'⟩:=div_unique A C _ _ _ _ _ _ h0 h1
    exact ⟨hp.symm ▸ hu0,hp.symm ▸ hu,hr'⟩
  · rintro ⟨hp0,hp,rfl⟩
    exact ⟨p,hp0,hp,rfl⟩

include P in
theorem scanFrameSlot3053(n T row j h s hd W p r:A.α)
    (hp:ltP A p (A.mul (num M 5) (A.succ T)))(hr:r=A.zero∨r=oneA A)
    (hf:ScanFrame3053 A P n T row j h s hd W):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row
      (A.add (cellBase2965 A P q n T) (prependBit A p r))) W↔
      ltP A A.zero p∧leP A p j∧r=oneA A):=by
  let B:=cellBase2965 A P q n T
  have hoff:ltP A (A.add B (prependBit A p r)) (width2965 A P q n T):=by
    rw [widthExact2965 A P]
    exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T p r hp hr)
  rw [hf _ hoff]
  exact ⟨fun h=>h.elim (fun hc=>False.elim (lt_not_le A C _ _ hc.1 (add_ge_left A _ _)))
    (scanTapeSlot3053 A P B j p r hr).mp,fun h=>Or.inr ((scanTapeSlot3053 A P B j p r hr).mpr h)⟩

include P in
theorem scanFrameTape3053(n T row j h s hd W:A.α)
    (hf:ScanFrame3053 A P n T row j h s hd W):
    InitialTape3045 A P n T row j W:=by
  intro p hp
  have h5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  have hk:=cellIndexBound2973 A P T A.zero p h5 hp
  have hz:cellIndex2973 A T A.zero p=p:=by unfold cellIndex2973;rw [zero_mul A C,zero_add A C]
  rw [hz] at hk
  constructor
  · rw [physicalAddr2965 A P,scanFrameSlot3053 A P _ _ _ _ _ _ _ _ _ _ hk (Or.inl rfl) hf]
    exact fun h=>(C).noZero _ h.2.2.symm
  · rw [physicalAddrLow2965 A P,scanFrameSlot3053 A P _ _ _ _ _ _ _ _ _ _ hk (Or.inr rfl) hf]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,rfl⟩⟩

include P in
theorem scanFrameBlank3053(n T row j h s hd W l p:A.α)
    (hj:leP A j T)(hl0:ltP A A.zero l)(hl5:ltP A l (num M 5))(hp:leP A p T)
    (hf:ScanFrame3053 A P n T row j h s hd W):
    pairAtI M W (cellAtI M q b n T row l p) A.zero:=by
  let k:=cellIndex2973 A T l p
  have hk:=cellIndexBound2973 A P T l p hl5 hp
  have h1:leP A (oneA A) l:=(succ_le_lt A C _ _).mpr hl0
  have hm:=mul_mono_left A C _ _ (A.succ T) h1
  change leP A (A.mul (A.succ T) (A.succ A.zero)) (A.mul (A.succ T) l) at hm
  rw [mul_one A C,mul_comm A C (A.succ T) l] at hm
  have hge:leP A (A.succ T) k:=le_trans A C _ _ _ hm (add_ge_left A _ _)
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
      ¬(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row
        (A.add (cellBase2965 A P q n T) (prependBit A k r))) W:=by
    rw [scanFrameSlot3053 A P _ _ _ _ _ _ _ _ _ _ hk hr hf]
    intro hb
    exact lt_not_le A C _ _ (lt_self_succ A C T) (le_trans A C _ _ _ hge (le_trans A C _ _ _ hb.2.1 hj))
  exact Or.inl ⟨rfl,by rw [allCellAddr2973 A P];exact hh _ (Or.inl rfl),
    by rw [allCellAddrLow2973 A P];exact hh _ (Or.inr rfl)⟩

include P in
theorem scanFrameOneHot3053(n T W h s row head j:A.α)
    (hs:ltP A s (qSize2973 A P q))(hh:ltP A h (A.add n (num M 2)))
    (hk:leP A head T)
    (hW:ScanFrame3053 A P n T row j h s head W):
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
    rw [stateAddr2973 A P,scanFrameCtl3053 A P _ _ _ _ _ _ _ _ _ (stateBelow2973 A P q n T a ha) hW]
    exact freeStateCtl3013 A P QB HB _ _ _ _ _ hbase ha
  · intro a ha
    rw [inputAddr2973 A P,scanFrameCtl3053 A P _ _ _ _ _ _ _ _ _ (inputBelow2973 A P q n T a ha) hW]
    rw [freeInputCtl3013 A P QB HB _ _ _ _ _ hs (add_ge_left A _ _)
      (add_lt_mono_left A C _ _ QB ha)]
    exact ⟨fun he=>add_cancel_left A C _ _ _ he,
      fun he=>congrArg (A.add QB) he⟩
  · intro j p hj hp
    let off:=rowAddr2965 A HB (A.succ T) j p
    have hoff:ltP A off (cellBase2965 A P q n T):=by
      change ltP A off (A.add HB (A.mul (num M 5) (A.succ T)))
      exact rowAddrBound2965 A P _ _ _ _ _ hj ((lt_succ_le A C _ _).mpr hp)
    rw [anyHeadAddr2989 A P,scanFrameCtl3053 A P _ _ _ _ _ _ _ _ _ hoff hW]
    exact freeHeadCtl3013 A P QB HB _ _ _ _ _ _ hbase hs hhb hkT
      ((lt_succ_le A C _ _).mpr hp) hj (succ_pos A C _)

#print axioms scanFrameOneHot3053
#print axioms scanFrameCtl3053
#print axioms scanTapeSlot3053
#print axioms scanFrameSlot3053
#print axioms scanFrameTape3053
#print axioms scanFrameBlank3053
end ATG.PAResearch.L2781
