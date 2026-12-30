import ShiftGrid2989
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

def shiftedWholeRule2997(q b n T x W start:A.α)(g:DFormula)(ρ:A.Env):Prop:=
  ∀i off,leP A (A.add start i) T→ltP A off (width2965 A P q n T)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start i) off) W↔
      feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) (dor g tapeLocalD2965))

-- Specialize the *complete* bit rule of OtherTapes to recover L2965's
-- exact tape0 linkage, without constructing a different second W.
include P in
theorem shiftedRuleLinked2997(q b n T x W start i:A.α)(g:DFormula)(ρ:A.Env)(hi:leP A (A.add start i) T)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→ltP A off (cellBase2965 A P q n T))
    (hW:shiftedWholeRule2997 A P q b n T x W start g ρ):
    linkedTape2957 A P q b n T (A.add start i) x i W:=by
  intro p hp
  change leP A p T at hp
  let B:=cellBase2965 A P q n T
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start i)
      (A.add B (prependBit A p r))) W↔tapeBitSpec2949 A P x n i (prependBit A p r)):=by
    let off:=A.add B (prependBit A p r)
    have hoff:ltP A off (width2965 A P q n T):=by
      rw [widthExact2965 A P]
      exact add_lt_mono_left A C _ _ B (tapeOffsetBound2965 A P T p r hp hr)
    rw [hW i off hi hoff,Arithmetic.dor_eval,tapeLocalExact2965 A P]
    constructor
    · rintro (hc|⟨u,he,hu⟩)
      · exact False.elim (lt_not_le A C _ _ (hg i off hc) (add_ge_left A B _))
      · have heq:prependBit A p r=u:=add_cancel_left A C _ _ _ he
        exact heq.symm ▸ hu
    · intro hu;exact Or.inr ⟨prependBit A p r,rfl,hu⟩
  exact ⟨(physicalAddr2965 A P q b n T (A.add start i) p).symm ▸ hh A.zero (Or.inl rfl),
    (physicalAddrLow2965 A P q b n T (A.add start i) p).symm ▸ hh (oneA A) (Or.inr rfl)⟩

-- Control slots preserved by the same W, with exact *negative*
-- characterization at every offset below cell base as well.
include P in
theorem shiftedRuleControl2997(q b n T x W start i off:A.α)(g:DFormula)(ρ:A.Env)
    (hi:leP A (A.add start i) T)(hoff:ltP A off (cellBase2965 A P q n T))
    (hW:shiftedWholeRule2997 A P q b n T x W start g ρ):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start i) off) W↔
      feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g):=by
  have hoff':ltP A off (width2965 A P q n T):=by
    rw [widthExact2965 A P]
    exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
  rw [hW i off hi hoff',Arithmetic.dor_eval,tapeLocalExact2965 A P]
  constructor
  · rintro (hc|⟨u,he,_⟩)
    · exact hc
    · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A _ u))
  · exact Or.inl

include P in
theorem shiftedOtherBlank2997(q b n T x W start i j p:A.α)(g:DFormula)(ρ:A.Env)
    (hn:leP A n T)(hi:leP A (A.add start i) T)(hj0:ltP A A.zero j)(hj5:ltP A j (num M 5))(hp:leP A p T)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→ltP A off (cellBase2965 A P q n T))
    (hW:shiftedWholeRule2997 A P q b n T x W start g ρ):
    pairAtI M W (cellAtI M q b n T (A.add start i) j p) A.zero:=by
  let k:=cellIndex2973 A T j p
  let B:=cellBase2965 A P q n T
  have hk:ltP A k (A.mul (num M 5) (A.succ T)):=cellIndexBound2973 A P T j p hj5 hp
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
      ¬(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start i)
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

#print axioms shiftedRuleLinked2997
#print axioms shiftedRuleControl2997
#print axioms shiftedOtherBlank2997
end ATG.PAResearch.L2781
