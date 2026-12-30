import CarryPrefix2949
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Native tape0 at physical cell k: blank at k=0 or k>n, else
-- 1 (false) or 2 (true), big-endian two-bit trit.
-- A single marked physical backing word of length 2*(T+1)+1.
-- Env [addr,n,i,x]; inner cell index j.
def tapeTrue2949:DFormula:=
    dand (dle (.var 3) (.var 0)) (bitD (.var 4) (.var 0))
def tapeAddrT2949:PATerm:=.mul twoT (.succ (.var 0))
def tapeBitsD2949:DFormula:=
  .ex (dand (dlt (.var 0) (.var 2))
    (dor (dand (.eq (.var 1) tapeAddrT2949) tapeTrue2949)
         (dand (.eq (.var 1) (.succ tapeAddrT2949)) (.neg tapeTrue2949))))

def tritAddr2949(j r:A.α):A.α:=prependBit A (A.succ j) r
def tapeBitSpec2949(x n i addr:A.α):Prop:=
  ∃j,ltP A j n∧
  ((addr=tritAddr2949 A j A.zero∧leP A i j∧(M).bit j x)∨
   (addr=tritAddr2949 A j (oneA A)∧¬(leP A i j∧(M).bit j x)))

include P in
theorem tapeBitsExact2949(x n i addr:A.α):
    feval E (Arithmetic.push addr (Arithmetic.push n (Arithmetic.push i (fun _=>x)))) tapeBitsD2949↔
    tapeBitSpec2949 A P x n i addr:=by
  unfold tapeBitsD2949 tapeBitSpec2949
  change (∃j,feval E (Arithmetic.push j (Arithmetic.push addr (Arithmetic.push n (Arithmetic.push i (fun _=>x))))) (dand _ _))↔_
  apply exists_congr
  intro j
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,
    Arithmetic.dand_eval,Arithmetic.dand_eval]
  let ρ:=Arithmetic.push j (Arithmetic.push addr (Arithmetic.push n (Arithmetic.push i (fun _=>x))))
  have ht:feval E ρ tapeTrue2949↔leP A i j∧(M).bit j x:=by
    unfold tapeTrue2949
    rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q]
    rfl
  change (ltP A j n∧
    ((addr=A.mul (twoA A) (A.succ j)∧feval E ρ tapeTrue2949)∨
      (addr=A.succ (A.mul (twoA A) (A.succ j))∧¬feval E ρ tapeTrue2949)))↔_
  rw [ht]
  unfold tritAddr2949 prependBit
  rw [(C).add0,add_one A C]

-- No collisions between the two physical bit slots of two tape cells.
include P in
theorem tritAddrInject2949(j k r s:A.α)(hr:r=A.zero∨r=oneA A)(hs:s=A.zero∨s=oneA A)
    (he:tritAddr2949 A j r=tritAddr2949 A k s):j=k∧r=s:=by
  unfold tritAddr2949 at he
  have h:=prepend_graph A P (A.succ j) r hr
  have h':=prepend_graph A P (A.succ k) s hs
  rw [he] at h
  obtain ⟨heq,hrs⟩:=div_unique A C _ _ _ _ _ _ h h'
  exact ⟨(C).inj _ _ heq,hrs⟩

include P in
theorem tapeAtTrue2949(x n i j:A.α)(hj:ltP A j n):
    tapeBitSpec2949 A P x n i (tritAddr2949 A j A.zero)↔
      leP A i j∧(M).bit j x:=by
  constructor
  · rintro ⟨k,_,⟨he,hbit⟩|⟨he,_⟩⟩
    · obtain ⟨heq,_⟩:=tritAddrInject2949 A P _ _ _ _ (Or.inl rfl) (Or.inl rfl) he
      exact heq.symm ▸ hbit
    · obtain ⟨_,heq⟩:=tritAddrInject2949 A P _ _ _ _ (Or.inl rfl) (Or.inr rfl) he
      exact False.elim ((C).noZero _ heq.symm)
  · intro h
    exact ⟨j,hj,Or.inl ⟨rfl,h⟩⟩

include P in
theorem tapeAtFalse2949(x n i j:A.α)(hj:ltP A j n):
    tapeBitSpec2949 A P x n i (tritAddr2949 A j (oneA A))↔
      ¬(leP A i j∧(M).bit j x):=by
  constructor
  · rintro ⟨k,_,⟨he,_⟩|⟨he,hbit⟩⟩
    · obtain ⟨_,heq⟩:=tritAddrInject2949 A P _ _ _ _ (Or.inr rfl) (Or.inl rfl) he
      exact False.elim ((C).noZero _ heq)
    · obtain ⟨heq,_⟩:=tritAddrInject2949 A P _ _ _ _ (Or.inr rfl) (Or.inr rfl) he
      exact heq.symm ▸ hbit
  · intro h
    exact ⟨j,hj,Or.inr ⟨rfl,h⟩⟩

include P in
theorem tapeAfterBlank2949(x n i j r:A.α)(hj:leP A n j)(hr:r=A.zero∨r=oneA A):
    ¬tapeBitSpec2949 A P x n i (tritAddr2949 A j r):=by
  rintro ⟨k,hk,⟨he,_⟩|⟨he,_⟩⟩
  · obtain ⟨heq,_⟩:=tritAddrInject2949 A P _ _ _ _ hr (Or.inl rfl) he
    exact lt_not_le A C _ _ hk (heq ▸ hj)
  · obtain ⟨heq,_⟩:=tritAddrInject2949 A P _ _ _ _ hr (Or.inr rfl) he
    exact lt_not_le A C _ _ hk (heq ▸ hj)

-- Actual representation of the complete physical tape, not just an
-- unbounded mapping. Big-endian 10=true and 01=false, outside support 00.
include P in
theorem tapeWordExists2949(x n i T:A.α):
    ∃W,(M).length W=A.succ (A.mul (twoA A) (A.succ T)) ∧
      ∀addr,ltP A addr (A.mul (twoA A) (A.succ T))→
        ((M).bit addr W↔tapeBitSpec2949 A P x n i addr):=by
  let ρ:A.Env:=Arithmetic.push n (Arithmetic.push i (fun _=>x))
  obtain ⟨W,hlen,hbits,_⟩:=actual_marked_comprehension A P tapeBitsD2949
    (A.mul (twoA A) (A.succ T)) ρ
  exact ⟨W,hlen,fun addr haddr=>(hbits addr haddr).trans (tapeBitsExact2949 A P x n i addr)⟩

#print axioms tapeBitsExact2949
#print axioms tritAddrInject2949
#print axioms tapeAtTrue2949
#print axioms tapeAtFalse2949
#print axioms tapeAfterBlank2949
#print axioms tapeWordExists2949
end ATG.PAResearch.L2781
