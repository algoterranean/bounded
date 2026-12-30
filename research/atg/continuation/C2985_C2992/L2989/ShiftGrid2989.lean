import JointGrid2973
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

-- Correct absolute chronology. Old dynShape bounds a work head by
-- the *actual elapsed row*, not a local carry counter k. With start>=1
-- the carry cursor k+1 fits row start+k; starting at row0 would fail.
include P in
theorem shiftedHeadBound2989(start k:A.α)(hs:leP A (oneA A) start):
    leP A (A.succ k) (A.add start k):=by
  have h:=add_mono_left A C _ _ k hs
  rw [add_one A C,add_comm A C k start] at h
  exact h

include P in
theorem shiftedSucc2989(start k:A.α):sc M (A.add start k)=A.add start (A.succ k):=by
  change A.add (A.add start k) (oneA A)=_
  rw [add_one A C,(C).addS]

-- row formula f has free [offset,local cursor,parameters].
-- Shifted formula has [offset,absolute row,start,parameters].
-- After witness k: [k,offset,row,start,parameters].
def shiftMap2989:TS
  | 0=>.var 1
  | 1=>.var 0
  | j+2=>.var (j+4)
def shiftD2989(f:DFormula):DFormula:=
  .ex (dand (.eq (.var 2) (.add (.var 3) (.var 0))) (substF shiftMap2989 f))

include P in
theorem shiftExact2989(f:DFormula)(start i off:A.α)(ρ:A.Env):
    feval E (Arithmetic.push off (Arithmetic.push i (Arithmetic.push start ρ))) (shiftD2989 f)↔
      ∃k,i=A.add start k∧feval E (Arithmetic.push off (Arithmetic.push k ρ)) f:=by
  unfold shiftD2989
  change (∃k,feval E (Arithmetic.push k (Arithmetic.push off (Arithmetic.push i
      (Arithmetic.push start ρ)))) (dand _ _))↔_
  apply exists_congr
  intro k
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push k (Arithmetic.push off (Arithmetic.push i
      (Arithmetic.push start ρ)))) shiftMap2989=Arithmetic.push off (Arithmetic.push k ρ):=by
    funext j;rcases j with _|_|j <;> rfl
  rw [he]
  rfl

-- Same marked physical packed rectangle, but local formula row k
-- is realized at absolute row start+k. Prior rows are unfilled (not
-- claimed to satisfy actual native initialization). Rank preserved.
include P in
theorem shiftedGrid2989(f h:DFormula)(base R width start:A.α)(ρ:A.Env):
    ∃W,(M).length W=A.succ (A.add base (A.mul R width))∧
      (∀a,ltP A a base→((M).bit a W↔feval E (Arithmetic.push a (Arithmetic.push start ρ)) h))∧
      (∀k off,ltP A (A.add start k) R→ltP A off width→
        ((M).bit (rowAddr2965 A base width (A.add start k) off) W↔
          feval E (Arithmetic.push off (Arithmetic.push k ρ)) f)):=by
  obtain ⟨W,hlen,hh,hr⟩:=markedRowGrid2965 A P (shiftD2989 f) h base R width
    (Arithmetic.push start ρ)
  refine ⟨W,hlen,hh,?_⟩
  intro k off hk hoff
  apply (hr _ off hk hoff).trans
  apply (shiftExact2989 A P f start (A.add start k) off ρ).trans
  constructor
  · rintro ⟨l,he,hl⟩
    have heq:k=l:=add_cancel_left A C _ _ _ he
    exact heq.symm ▸ hl
  · exact fun hf=>⟨k,rfl,hf⟩

-- Relate actual historical shifted tape0 rows in single W to local
-- carry positions. All control bits below cellBase remain available
-- at their shifted absolute row and all rank-header bits retained.
include P in
theorem shiftedCarryGrid2989(q b n T x start:A.α)(g h:DFormula)(ρ:A.Env)
    (hg:∀k off,feval E (Arithmetic.push off (Arithmetic.push k
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→ltP A off (cellBase2965 A P q n T)):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a W↔
        feval E (Arithmetic.push a (Arithmetic.push start (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) h))∧
      (∀k off,leP A (A.add start k) T→ltP A off (cellBase2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start k) off) W↔
          feval E (Arithmetic.push off (Arithmetic.push k (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g))∧
      ∀k,leP A (A.add start k) T→linkedTape2957 A P q b n T (A.add start k) x k W:=by
  let B:=cellBase2965 A P q n T
  let base:=rankSize2965 A P q b
  let L:=width2965 A P q n T
  let ξ:=carryParams2965 A n x B ρ
  obtain ⟨W,hlen,hheader,hr⟩:=shiftedGrid2989 A P (dor g tapeLocalD2965)
    h base (A.succ T) L start ξ
  refine ⟨W,hlen,hheader,?_,?_⟩
  · intro k off hk hoff
    have hk':ltP A (A.add start k) (A.succ T):=(lt_succ_le A C _ _).mpr hk
    have hoff':ltP A off L:=by
      change ltP A off (width2965 A P q n T)
      rw [widthExact2965 A P]
      exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
    rw [hr k off hk' hoff',Arithmetic.dor_eval,tapeLocalExact2965 A P]
    constructor
    · rintro (hc|⟨u,he,_⟩)
      · exact hc
      · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A B u))
    · exact Or.inl
  · intro k hk p hp
    have hk':ltP A (A.add start k) (A.succ T):=(lt_succ_le A C _ _).mpr hk
    have hh(r:A.α)(hr0:r=A.zero∨r=oneA A):
      ((M).bit (rowAddr2965 A base L (A.add start k) (A.add B (prependBit A p r))) W↔
        tapeBitSpec2949 A P x n k (prependBit A p r)):=by
      let off:=A.add B (prependBit A p r)
      have hlt:ltP A off L:=by
        change ltP A off (width2965 A P q n T)
        rw [widthExact2965 A P]
        exact add_lt_mono_left A C _ _ B (tapeOffsetBound2965 A P T p r hp hr0)
      rw [hr k off hk' hlt,Arithmetic.dor_eval,tapeLocalExact2965 A P]
      constructor
      · rintro (hc|⟨u,he,hu⟩)
        · exact False.elim (lt_not_le A C _ _ (hg k off hc) (add_ge_left A B _))
        · have heq:prependBit A p r=u:=add_cancel_left A C _ _ _ he
          exact heq.symm ▸ hu
      · exact fun hu=>Or.inr ⟨prependBit A p r,rfl,hu⟩
    exact ⟨(physicalAddr2965 A P q b n T (A.add start k) p).symm ▸ hh A.zero (Or.inl rfl),
      (physicalAddrLow2965 A P q b n T (A.add start k) p).symm ▸ hh (oneA A) (Or.inr rfl)⟩

#print axioms shiftedHeadBound2989
#print axioms shiftedSucc2989
#print axioms shiftExact2989
#print axioms shiftedGrid2989
#print axioms shiftedCarryGrid2989
end ATG.PAResearch.L2781
