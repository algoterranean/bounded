import CarryGrid2965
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
theorem scActual2965(x:A.α):sc M x=A.succ x:=add_one A C x

-- The same represented W contains every row of the successful true-bit
-- carry prefix, not a separate witness W for each row. The read trit
-- at the head is 2 and the original dynNextWork tape0 update writes 1,
-- preserving all other cells. Control/header bits can be included
-- by g,h at their exact disjoint layout positions.
include P in
theorem packedTrueCarry2965(q b n T x c:A.α)(hc:leP A c n)(hcT:leP A c T)
    (hpre:lowerOnes2941 A P x c)(g h:DFormula)(ρ:A.Env)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→
      ltP A off (cellBase2965 A P q n T)):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      ∀i,ltP A i c→
        pairAtI M W (cellAtI M q b n T i A.zero (A.succ i)) (num M 2)∧
        workUpdateI M q b n T i A.zero (A.succ i) (oneA A) W:=by
  obtain ⟨W,hlen,hrows⟩:=linkedCarryGrid2965 A P q b n T x g h ρ hg
  refine ⟨W,hlen,?_⟩
  intro i hi
  have hin:ltP A i n:=lt_le_trans A C _ _ _ hi hc
  have hiT:ltP A i T:=lt_le_trans A C _ _ _ hi hcT
  have hsucc:leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hiT
  have h0:=hrows i (lt_le A _ _ hiT)
  have h1:=hrows (A.succ i) hsucc
  have h1':linkedTape2957 A P q b n T (sc M i) x (A.succ i) W:=by
    rw [scActual2965 A P];exact h1
  refine ⟨?_,carryTrueWork2957 A P q b n T i x i W hin h0 h1'⟩
  obtain ⟨hhigh,hlow⟩:=h0 (A.succ i) hsucc
  refine Or.inr (Or.inr ⟨rfl,?_,?_⟩)
  · exact hhigh.mpr ((tapeAtTrue2949 A P _ _ _ _ hin).mpr ⟨le_refl A C _,hpre i hi⟩)
  · intro hb
    exact ((tapeAtFalse2949 A P _ _ _ _ hin).mp (hlow.mp hb)) ⟨le_refl A C _,hpre i hi⟩

#print axioms packedTrueCarry2965
end ATG.PAResearch.L2781
