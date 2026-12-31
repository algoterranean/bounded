import ClausePhase3450
namespace ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

theorem numMul3458(a b:Nat):N (a*b)=A.mul (N a) (N b):=by
  induction b with
  | zero=>rw [Nat.mul_zero,show N 0=A.zero from rfl,(C).mul0]
  | succ b ih=>rw [Nat.mul_succ,numAdd2973 A P,ih,numSucc2973 A P,(C).mulS]
theorem scAdd3458(x:A.α):sc M x=A.add x (N 1):=by rw [scEq3005 A P,numSucc2973 A P 0,show N 0=A.zero from rfl,(C).addS,(C).add0]
theorem next3Add3458(x:A.α):next3_3442 A P x=A.add x (N 3):=by
  unfold next3_3442
  simp only [scAdd3458 A P,add_assoc A C]
  rw [←numAdd2973 A P,←numAdd2973 A P]

-- A literal of variable name v has v+3 triple tokens (sign, v+1
-- strokes, terminator). Its actual original integrated O clause
-- elapsed time is exactly FOUR times that token count, including
-- cap test, rewind, and origin exit. Earlier parser chronology for
-- a different verifier has a different cap/marker overhead.
theorem literalCost3458(row v:A.α):
    sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P row)) v))) (A.succ v)) =
      A.add row (A.mul (N 4) (A.add v (N 3))):=by
  have hsucc:A.succ v=A.add v (N 1):=(scEq3005 A P v).symm.trans (scAdd3458 A P v)
  simp only [next3Add3458 A P,tripleAt3434,scAdd3458 A P,hsucc]
  rw [mul_add A C,←numMul3458 A P,show N 4=A.add (N 3) (N 1) from (numAdd2973 A P 3 1),add_mul A C]
  have h1:A.mul (N 1) v=v:=by rw [mul_comm A C,numSucc2973 A P 0];exact mul_one A C _
  rw [h1]
  -- Rearrange only actual PA addition, then combine constant numerals.
  letI : Std.Associative A.add := ⟨add_assoc A C⟩
  letI : Std.Commutative A.add := ⟨add_comm A C⟩
  calc
    _ = A.add (A.add (A.add row (A.mul (N 3) v)) v) (A.add (A.add (A.add (N 3) (N 3)) (N 3)) (A.add (A.add (N 1) (N 1)) (N 1))) := by ac_rfl
    _ = _ := by
      rw [←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P]
      simp only [add_assoc A C]

theorem literalInput3458(ip v:A.α):
    next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) v)=
      A.add ip (A.mul (N 3) (A.add v (N 3))):=by
  simp only [next3Add3458 A P,tripleAt3434,mul_add A C]
  rw [←numMul3458 A P]
  letI : Std.Associative A.add := ⟨add_assoc A C⟩
  letI : Std.Commutative A.add := ⟨add_comm A C⟩
  calc
    _ = A.add (A.add ip (A.mul (N 3) v)) (A.add (A.add (N 3) (N 3)) (N 3)):=by ac_rfl
    _ = _ := by rw [←numAdd2973 A P,←numAdd2973 A P,add_assoc A C]

theorem rowCost3458(plan:ClausePlan3450 A)(k:A.α):
    nextRow3450 A P plan k=A.add (row3450 A P plan k) (A.mul (N 4) (A.add (var3450 A P plan k) (N 3))):=
  literalCost3458 A P _ _
theorem ipCost3458(plan:ClausePlan3450 A)(k:A.α):
    nextIp3450 A P plan k=A.add (ip3450 A P plan k) (A.mul (N 3) (A.add (var3450 A P plan k) (N 3))):=
  literalInput3458 A P _ _
#print axioms numMul3458
#print axioms scAdd3458
#print axioms next3Add3458
#print axioms literalCost3458
#print axioms literalInput3458
#print axioms rowCost3458
#print axioms ipCost3458
end ATG.PAResearch.L3458
