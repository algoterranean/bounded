import WorkOffsets3245
import FivePlans3245
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.TwoSorted
open Arithmetic (feval beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Exact entire historical row at destination time: original control bits,
-- then all five work head and tape-cell fields.
def FullRowRel3245(off q n T srcI W s h oa ob na nb wa wb base width:A.α):Prop:=
  off=s∨off=A.add (qSize2973 A P q) h∨
   (leP A (headBase2973 A P q n) off∧
     WorkRel3245 A P off (headBase2973 A P q n) (cellBase2965 A P q n T) (A.succ T)
      base width srcI W oa ob na nb wa wb)
include P in
theorem packedFullRow3245(q b n T srcI target W s h oa ob na nb wa wb:A.α):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))∧
      (∀i off,leP A i T→ltP A off (width2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) V↔
          (i=target∧FullRowRel3245 A P off q n T srcI W s h oa ob na nb wa wb (rankSize2965 A P q b) (width2965 A P q n T))∨
          (i≠target∧(M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W))):=by
  let base:=rankSize2965 A P q b
  let width:=width2965 A P q n T
  let HB:=headBase2973 A P q n
  let CB:=cellBase2965 A P q n T
  let ρ:=workParams3245 A HB CB (A.succ T) base width srcI W oa ob na nb wa wb
  obtain ⟨V,hV,hRank,hRow⟩:=patchWholeRow3237 A P (controls3237 workRule3245) base width
     (A.succ T) target W (ctrlParams3237 A s h (qSize2973 A P q) HB ρ)
  refine ⟨V,hV,hRank,?_⟩
  intro i off hi hoff
  rw [hRow i off ((lt_succ_le A C _ _).mpr hi) hoff,controlsExact3237 A P]
  unfold FullRowRel3245
  rw [workRuleExact3245 A P]
#print axioms packedFullRow3245
end ATG.PAResearch.L3245
