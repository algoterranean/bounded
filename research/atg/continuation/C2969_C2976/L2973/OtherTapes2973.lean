import CarryControl2973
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

include P in
theorem numAdd2973(a b:Nat):num M (a+b)=A.add (num M a) (num M b):=by
  induction b with
  | zero=>change num M a=A.add (num M a) A.zero;rw [(C).add0]
  | succ b ih=>
    change A.add (num M (a+b)) (oneA A)=A.add (num M a) (A.add (num M b) (oneA A))
    rw [ih,add_assoc A C]

include P in
theorem twoTimesFive2973:A.mul (twoA A) (num M 5)=num M 10:=by
  rw [two_mul A C,←numAdd2973 A P 5 5]

-- Numeric coordinate in all five actual tapes; a slot has cell number
-- j*(T+1)+p, then big-endian two-bit encoding.
def cellIndex2973(T j p:A.α):A.α:=A.add (A.mul j (A.succ T)) p

include P in
theorem cellIndexBound2973(T j p:A.α)(hj:ltP A j (num M 5))(hp:leP A p T):
    ltP A (cellIndex2973 A T j p) (A.mul (num M 5) (A.succ T)):=by
  have h:=rowAddrBound2965 A P A.zero (A.succ T) (num M 5) j p hj
    ((lt_succ_le A C _ _).mpr hp)
  unfold rowAddr2965 at h
  rw [zero_add A C,zero_add A C] at h
  exact h

include P in
theorem cellOffsetBound2973(T k r:A.α)
    (hk:ltP A k (A.mul (num M 5) (A.succ T)))
    (hr:r=A.zero∨r=oneA A):
    ltP A (prependBit A k r) (A.mul (num M 10) (A.succ T)):=by
  let N:=A.mul (num M 5) (A.succ T)
  have hsucc:leP A (A.succ k) N:=(succ_le_lt A C _ _).mpr hk
  have hm:=mul_mono_left A C _ _ (twoA A) hsucc
  rw [(C).mulS,←mul_assoc A C,twoTimesFive2973 A P] at hm
  have hrlt:ltP A r (twoA A):=by
    rcases hr with rfl|rfl
    · exact succ_pos A C _
    · exact lt_self_succ A C _
  exact lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hrlt) hm

include P in
theorem allCellAddr2973(q b n T i j p:A.α):
    cellAtI M q b n T i j p=
    rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (cellBase2965 A P q n T) (prependBit A (cellIndex2973 A T j p) A.zero)):=by
  unfold cellAtI rowAddr2965 rowBaseI rankSize2965 width2965 cellBase2965 prependBit sc cellIndex2973
  change A.add (A.add (A.mul (A.add q (num M 2)) b)
    (A.mul i (A.add (rowSizeI M q n T) A.zero)))
    (A.add (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2))) (A.mul (num M 5) (A.add T (oneA A))))
      (A.mul (num M 2) (A.add (A.mul j (A.add T (oneA A))) p)))=_
  rw [add_one A C,numTwo2965 A P]
  simp only [(C).add0]

include P in
theorem allCellAddrLow2973(q b n T i j p:A.α):
    sc M (cellAtI M q b n T i j p)=
    rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (cellBase2965 A P q n T) (prependBit A (cellIndex2973 A T j p) (oneA A))):=by
  rw [allCellAddr2973 A P]
  unfold sc rowAddr2965 prependBit
  change A.add (A.add (A.add (rankSize2965 A P q b) (A.mul i (width2965 A P q n T)))
      (A.add (cellBase2965 A P q n T) (A.add (A.mul (twoA A) (cellIndex2973 A T j p)) A.zero))) (oneA A)=_
  simp only [(C).add0,add_assoc A C]

-- Other tape cell index starts at T+1, so can never be an actual
-- assignment cell (width n≤T). No spurious set trit in other tapes.
include P in
theorem otherSpecBlank2973(x n T row j p r:A.α)(hn:leP A n T)
    (hj:ltP A A.zero j)(hr:r=A.zero∨r=oneA A):
    ¬tapeBitSpec2949 A P x n row (prependBit A (cellIndex2973 A T j p) r):=by
  have h1:leP A (oneA A) j:=(succ_le_lt A C _ _).mpr hj
  have hm:=mul_mono_left A C _ _ (A.succ T) h1
  change leP A (A.mul (A.succ T) (A.succ A.zero)) (A.mul (A.succ T) j) at hm
  rw [mul_one A C,mul_comm A C (A.succ T) j] at hm
  have hk:leP A (A.succ T) (cellIndex2973 A T j p):=
    le_trans A C _ _ _ hm (add_ge_left A _ _)
  rcases zero_or_succ A C (cellIndex2973 A T j p) with hz|⟨k,hk'⟩
  · rw [hz] at hk
    exact False.elim (lt_not_le A C _ _ (succ_pos A C _) hk)
  · rw [hk'] at hk ⊢
    have hTk:leP A T k:=by
      obtain ⟨d,hd⟩:=hk;rw [succ_add A C] at hd
      exact ⟨d,(C).inj _ _ hd⟩
    exact tapeAfterBlank2949 A P x n row k r (le_trans A C _ _ _ hn hTk) hr

-- Real layout predicate: on all bounded row/address coordinates, W
-- contains exactly the old header-decoupled control-or-tape formula.
def wholeCarryRule2973(q b n T x W:A.α)(g:DFormula)(ρ:A.Env):Prop:=
  ∀i off,leP A i T→ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W↔
      feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) (dor g tapeLocalD2965))

include P in
theorem wholeCarryGrid2973(q b n T x:A.α)(g header:DFormula)(ρ:A.Env):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧wholeCarryRule2973 A P q b n T x W g ρ:=by
  obtain ⟨W,hlen,_,hr⟩:=markedRowGrid2965 A P (dor g tapeLocalD2965) header
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T)
    (carryParams2965 A n x (cellBase2965 A P q n T) ρ)
  exact ⟨W,hlen,fun i off hi hoff=>hr i off ((lt_succ_le A C _ _).mpr hi) hoff⟩

-- For that same actual W, other tapes are all genuine blank trits.
include P in
theorem otherTapeBlank2973(q b n T x W i j p:A.α)(g:DFormula)(ρ:A.Env)
    (hn:leP A n T)(hi:leP A i T)(hj0:ltP A A.zero j)(hj5:ltP A j (num M 5))(hp:leP A p T)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→ltP A off (cellBase2965 A P q n T))
    (hW:wholeCarryRule2973 A P q b n T x W g ρ):
    pairAtI M W (cellAtI M q b n T i j p) A.zero:=by
  let k:=cellIndex2973 A T j p
  let B:=cellBase2965 A P q n T
  have hk:ltP A k (A.mul (num M 5) (A.succ T)):=cellIndexBound2973 A P T j p hj5 hp
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
      ¬(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
        (A.add B (prependBit A k r))) W:=by
    let off:=A.add B (prependBit A k r)
    have hoff:ltP A off (width2965 A P q n T):=by
      rw [widthExact2965 A P]
      exact add_lt_mono_left A C _ _ _ (cellOffsetBound2973 A P T k r hk hr)
    rw [hW i off hi hoff,Arithmetic.dor_eval,tapeLocalExact2965 A P]
    rintro (hc|⟨u,he,hu⟩)
    · exact lt_not_le A C _ _ (hg i off hc) (add_ge_left A B _)
    · have heq:prependBit A k r=u:=add_cancel_left A C _ _ _ he
      exact otherSpecBlank2973 A P x n T i j p r hn hj0 hr (heq.symm ▸ hu)
  exact Or.inl ⟨rfl,by rw [allCellAddr2973 A P];exact hh A.zero (Or.inl rfl),
    by rw [allCellAddrLow2973 A P];exact hh (oneA A) (Or.inr rfl)⟩

#print axioms cellIndexBound2973
#print axioms cellOffsetBound2973
#print axioms allCellAddr2973
#print axioms allCellAddrLow2973
#print axioms otherSpecBlank2973
#print axioms wholeCarryGrid2973
#print axioms otherTapeBlank2973
end ATG.PAResearch.L2781
