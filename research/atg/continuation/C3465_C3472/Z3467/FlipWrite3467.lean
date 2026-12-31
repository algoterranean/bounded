import SignFlip3467
import StaticOut3463
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.PAResearch.A3433 ATG.PAResearch.ROOT3463
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem flipWriteRow3467:StillTable 26 0 1 27 0 0 1 0:=by unfold StillTable;decide

-- Actual original flipWrite row, with the query head already on the
-- sign bit of the appended negative unit. It clears exactly that bit
-- and moves left into state27, preserving original input and old output.
include P in
theorem actualFlipWrite3467(ρ:A.Env)(q b n T i e W F mx k U0 U1 r out f prev:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hr:leP A r mx)
    (hout:leP A out T)(hf:ltP A f k)(hprev:A.succ prev=A.add (queryBase3431 A mx) f)
    (hbit:(M).bit f U0)(hb:∀j,ltP A j k→((M).bit j U1↔j≠f∧(M).bit j U0))
    (hframe:ReboundFrame A P q b n T i (num M 26) (A.succ n)
       (A.add (queryBase3431 A mx) f) mx k U0 r out W):
    ReboundFrame A P q b n T (A.succ i) (num M 27) (A.succ n) prev mx k U1 r out W:=by
  let old:=A.add (queryBase3431 A mx) f
  have hc:ReboundV A P mx k U0 r (num M 1) old=num M 1:=by
    unfold ReboundV old
    simp only [nOneNe A P,if_false]
    rw [countRawPayload3439 A P mx k U0 A.zero r f hr hf];simp [hbit]
  have hh:=stillPhysicalOut A P ρ q b n T i e W F out 26 0 1 27 0 0 1 0
    (CountH A A.zero old) (CountH A A.zero prev) (ReboundV A P mx k U0 r) (ReboundV A P mx k U1 r)
    ctx ht (by decide) (by decide) (by decide) flipWriteRow3467
    (by simp [CountH,ReboundV,show num M 0=A.zero by rfl])
    (by simpa [CountH,nOneNe A P] using hc)
    (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
    (by simp [CountH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P];exact hprev.symm)⟩)
    (by intro p hp;constructor <;> intro _ <;> simp [CountH,ReboundV,show num M 0=A.zero by rfl])
    (by intro p hp;simpa [CountH,nOneNe A P,old,show num M 0=A.zero by rfl] using reboundClearBit3467 A P mx k U0 U1 r f p hr hf hb)
    hout hframe
  unfold staticDestV at hh
  rw [flipWriteRow3467.1,if_pos (by decide:27<68),scEq3005 A P] at hh
  exact hh

#print axioms flipWriteRow3467
#print axioms actualFlipWrite3467
end ATG.PAResearch.Z3467
