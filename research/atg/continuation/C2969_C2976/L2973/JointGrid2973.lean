import OtherTapes2973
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

-- Specialize the *complete* bit rule of OtherTapes to recover L2965's
-- exact tape0 linkage, without constructing a different second W.
include P in
theorem wholeRuleLinked2973(q b n T x W i:A.α)(g:DFormula)(ρ:A.Env)(hi:leP A i T)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→ltP A off (cellBase2965 A P q n T))
    (hW:wholeCarryRule2973 A P q b n T x W g ρ):
    linkedTape2957 A P q b n T i x i W:=by
  intro p hp
  change leP A p T at hp
  let B:=cellBase2965 A P q n T
  have hh(r:A.α)(hr:r=A.zero∨r=oneA A):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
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
  exact ⟨(physicalAddr2965 A P q b n T i p).symm ▸ hh A.zero (Or.inl rfl),
    (physicalAddrLow2965 A P q b n T i p).symm ▸ hh (oneA A) (Or.inr rfl)⟩

-- Control slots preserved by the same W, with exact *negative*
-- characterization at every offset below cell base as well.
include P in
theorem wholeRuleControl2973(q b n T x W i off:A.α)(g:DFormula)(ρ:A.Env)
    (hi:leP A i T)(hoff:ltP A off (cellBase2965 A P q n T))
    (hW:wholeCarryRule2973 A P q b n T x W g ρ):
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W↔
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

-- A single actual physical W for controls, complete tape0 rows, and
-- all other blank cells, in the same arbitrary nonstandard PA model.
include P in
theorem jointCarryGrid2973(q b n T x h s:A.α)(hn:leP A n T)(header:DFormula):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀i,leP A i T→linkedTape2957 A P q b n T i x i W)∧
      (∀i off,leP A i T→ltP A off (cellBase2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W↔
          feval E (Arithmetic.push off (Arithmetic.push i
            (carryParams2965 A n x (cellBase2965 A P q n T)
              (controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s)))) controlD2973))∧
      (∀i j p,leP A i T→ltP A A.zero j→ltP A j (num M 5)→leP A p T→
        pairAtI M W (cellAtI M q b n T i j p) A.zero):=by
  let ρ:=controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s
  have hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
    (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) controlD2973→ltP A off (cellBase2965 A P q n T):=
    fun i off hf=>controlSupport2973 A P _ _ _ _ _ _ _ _ hf
  obtain ⟨W,hlen,hW⟩:=wholeCarryGrid2973 A P q b n T x controlD2973 header ρ
  exact ⟨W,hlen,
    fun i hi=>wholeRuleLinked2973 A P q b n T x W i controlD2973 ρ hi hg hW,
    fun i off hi hoff=>wholeRuleControl2973 A P q b n T x W i off controlD2973 ρ hi hoff hW,
    fun i j p hi hj0 hj5 hp=>otherTapeBlank2973 A P q b n T x W i j p controlD2973 ρ hn hi hj0 hj5 hp hg hW⟩

#print axioms wholeRuleLinked2973
#print axioms wholeRuleControl2973
#print axioms jointCarryGrid2973
end ATG.PAResearch.L2781
