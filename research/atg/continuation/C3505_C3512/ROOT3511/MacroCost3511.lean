import FirstTail3511
import ReadBudget3492
import PreparePath3476
import MonotoneBudget3479
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.D3492 ATG.PAResearch.D3452 ATG.PAResearch.D3468
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Arithmetic reserve only. No transition existence is inferred by this bound.
noncomputable def writeBudget3511(cols:A.α):A.α:=
 A.add (A.add (num M 52) (A.mul (num M 16) cols))
   (A.add (gridEnd3452 A P cols) (num M 2))
noncomputable def preciseMacroCap3511(cols:A.α):A.α:=
 A.add (A.add
   (A.succ (A.add (gridEnd3452 A P (A.succ cols)) (gridEnd3452 A P (A.succ cols))))
   (A.add (A.mul (num M 5) (readBudget3492 A P cols)) (num M 1)))
   (A.add (A.mul (num M 5) (writeBudget3511 A P (A.succ cols))) (num M 2))
noncomputable def macroCost3511(T:A.α):A.α:=A.mul (num M 1000) (A.add T (num M 2))

include P in
theorem scaleConst3511(k:Nat)(x:A.α)(hx:leP A (oneA A) x):
 leP A (num M k) (A.mul (num M k) x):=by
 have h:=mul_mono_left A C (oneA A) x (num M k) hx
 change leP A (A.mul (num M k) (A.succ A.zero)) (A.mul (num M k) x) at h
 rwa [mul_one A C] at h

include P in
theorem scaleSum3511(k l:Nat)(a b x:A.α)
 (ha:leP A a (A.mul (num M k) x))(hb:leP A b (A.mul (num M l) x)):
 leP A (A.add a b) (A.mul (num M (k+l)) x):=by
 rw [numAdd2973 A P,add_mul A C]
 exact addMono3479 A P _ _ _ _ ha hb

include P in
theorem scaleTimes3511(k l:Nat)(a x:A.α)(ha:leP A a (A.mul (num M l) x)):
 leP A (A.mul (num M k) a) (A.mul (num M (k*l)) x):=by
 rw [numMul2981 A P,mul_assoc A C]
 exact mul_mono_left A C _ _ _ ha

include P in
theorem scaleSucc3511(k:Nat)(a x:A.α)(ha:leP A a (A.mul (num M k) x))(hx:leP A (oneA A) x):
 leP A (A.succ a) (A.mul (num M (k+1)) x):=by
 have h:=scaleSum3511 A P k 1 a (num M 1) x ha (scaleConst3511 A P 1 x hx)
 have he:A.add a (num M 1)=A.succ a:=by rw [show num M 1=oneA A from zero_add A C _,add_one A C]
 rw [he] at h
 exact h

include P in
theorem gridScale3511(cols x:A.α)(hc:leP A cols x)(hx:leP A (oneA A) x):
 leP A (gridEnd3452 A P cols) (A.mul (num M 16) x):=by
 unfold gridEnd3452
 exact scaleSucc3511 A P 15 _ x (mul_mono_left A C _ _ _ hc) hx

include P in
theorem readScale3511(cols x:A.α)(hc:leP A (A.succ cols) x)(hx:leP A (oneA A) x):
 leP A (readBudget3492 A P cols) (A.mul (num M 52) x):=by
 unfold readBudget3492
 exact scaleSum3511 A P 36 16 _ _ x
   (scaleSum3511 A P 32 4 _ _ x (scaleSum3511 A P 16 16 _ _ x (scaleConst3511 A P 16 x hx)
     (mul_mono_left A C _ _ _ (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C cols)) hc)))
     (scaleConst3511 A P 4 x hx)) (gridScale3511 A P _ x hc hx)

include P in
theorem writeScale3511(cols x:A.α)(hc:leP A cols x)(hx:leP A (oneA A) x):
 leP A (writeBudget3511 A P cols) (A.mul (num M 86) x):=by
 unfold writeBudget3511
 exact scaleSum3511 A P 68 18 _ _ x
   (scaleSum3511 A P 52 16 _ _ x (scaleConst3511 A P 52 x hx) (mul_mono_left A C _ _ _ hc))
   (scaleSum3511 A P 16 2 _ _ x (gridScale3511 A P cols x hc hx) (scaleConst3511 A P 2 x hx))

-- Covers setup, five complete reads, choose, five write/move/rewinds and
-- at most two final source input-arrival transitions, uniformly in i.
include P in
theorem preciseMacroBound3511(cols T:A.α)(hc:leP A cols T):
 leP A (preciseMacroCap3511 A P cols) (macroCost3511 A P T):=by
 let x:=A.add T (num M 2)
 have hx:leP A (oneA A) x:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) (add_ge_right A C _ _)
 have hcols:leP A (A.succ cols) x:=by
   have h:=ATG.PAResearch.A3417.succMono A P _ _ hc
   apply le_trans A C _ _ _ h
   have he:A.succ T=A.add T (num M 1):=by rw [show num M 1=oneA A from zero_add A C _,add_one A C]
   rw [he]
   exact add_mono_left A C _ _ _ (numMono2965 A P 1 2 (by decide))
 have hg:=gridScale3511 A P (A.succ cols) x hcols hx
 have hp:=scaleSucc3511 A P 32 _ x (scaleSum3511 A P 16 16 _ _ x hg hg) hx
 have hr:=scaleTimes3511 A P 5 52 _ x (readScale3511 A P cols x hcols hx)
 have hw:=scaleTimes3511 A P 5 86 _ x (writeScale3511 A P (A.succ cols) x hcols hx)
 have h:=scaleSum3511 A P 294 432 _ _ x
   (scaleSum3511 A P 33 261 _ _ x hp (scaleSum3511 A P 260 1 _ _ x hr (scaleConst3511 A P 1 x hx)))
   (scaleSum3511 A P 430 2 _ _ x hw (scaleConst3511 A P 2 x hx))
 unfold preciseMacroCap3511 macroCost3511
 exact le_trans A C _ _ _ h (ATG.PAResearch.ROOT3479.mulMonoRight3479 A P _ _ _ (numMono2965 A P 726 1000 (by decide)))

-- The macro induction budget is additive in actual elapsed source rows.
include P in
theorem macroAdvanceBound3511(start cost i row nxt:A.α)
 (hrow:leP A row (A.add start (A.mul cost i)))(hstep:leP A nxt (A.add row cost)):
 leP A nxt (A.add start (A.mul cost (A.succ i))):=by
 rw [(C).mulS,←add_assoc A C]
 exact le_trans A C _ _ _ hstep (addMono3479 A P _ _ _ _ hrow (le_refl A C _))

include P in
theorem macroUniformHorizon3511(start cap i T row:A.α)
 (hi:leP A i T)(hr:leP A row (A.add start (A.mul (macroCost3511 A P T) i)))
 (hcap:leP A (A.add start (A.mul (macroCost3511 A P T) T)) cap):
 leP A row cap:=by
 exact le_trans A C _ _ _ hr (le_trans A C _ _ _ (addMono3479 A P _ _ _ _ (le_refl A C _) (mul_mono_left A C _ _ _ hi)) hcap)

#print axioms scaleConst3511
#print axioms scaleSum3511
#print axioms scaleTimes3511
#print axioms scaleSucc3511
#print axioms gridScale3511
#print axioms readScale3511
#print axioms writeScale3511
#print axioms preciseMacroBound3511
#print axioms macroAdvanceBound3511
#print axioms macroUniformHorizon3511
end ATG.PAResearch.ROOT3511
