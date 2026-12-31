import MacroCost3511
import FinishBudget3497
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.A3497
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Relative reserve from the compiled state67 call through signed cleanup.
-- This is a bound on the composed budget, not actual source-core totality.
noncomputable def callReserve3511(T raw:A.α):A.α:=
 endCap3497 A P (A.add (num M 33) (A.mul (macroCost3511 A P T) T)) (A.succ T) raw

include P in
theorem callQuadraticReserve3511(T raw:A.α):
 let x:=A.add (A.add T raw) (num M 2)
 leP A (callReserve3511 A P T raw) (A.mul (num M 1100) (A.mul x x)):=by
 let x:=A.add (A.add T raw) (num M 2)
 let y:=A.mul x x
 have hx:leP A (oneA A) x:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) (add_ge_right A C _ _)
 have hxy:leP A x y:=by
   have h:=mul_mono_left A C (oneA A) x x hx
   change leP A (A.mul x (A.succ A.zero)) y at h
   rwa [mul_one A C] at h
 have hy:=le_trans A C _ _ _ hx hxy
 have hT2:leP A (A.add T (num M 2)) x:=
   addMono3479 A P _ _ _ _ (add_ge_left A _ _) (le_refl A C _)
 have hT:leP A T x:=le_trans A C _ _ _ (add_ge_left A _ _) hT2
 have hts:leP A (A.succ T) x:=by
   rw [←add_one A C T,show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (numMono2965 A P 1 2 (by decide))) hT2
 have hr:leP A raw x:=le_trans A C _ _ _ (add_ge_right A C _ _) (add_ge_left A _ _)
 have hts':leP A (A.succ T) y:=le_trans A C _ _ _ hts hxy
 have hr':leP A raw y:=le_trans A C _ _ _ hr hxy
 have hM:leP A (A.mul (macroCost3511 A P T) T) (A.mul (num M 1000) y):=by
   unfold macroCost3511
   rw [mul_assoc A C]
   exact mul_mono_left A C _ _ _ (mulMono3479 A P _ _ _ _ hT2 hT)
 have h33:=scaleConst3511 A P 33 y hy
 have he:=scaleSum3511 A P 33 1000 _ _ y h33 hM
 have h2:=scaleConst3511 A P 2 y hy
 have h15:=mul_mono_left A C _ _ (num M 15) hts'
 have hclear:=scaleSucc3511 A P 30 _ y (scaleSum3511 A P 15 15 _ _ y h15 h15) hy
 have hraw:leP A (A.succ (A.succ raw)) (A.mul (num M 3) y):=by
   have h0:leP A raw (A.mul (num M 1) y):=by
     rw [show num M 1=oneA A from zero_add A C _,mul_comm A C,show oneA A=A.succ A.zero from rfl,mul_one A C];exact hr'
   exact scaleSucc3511 A P 2 _ y (scaleSucc3511 A P 1 _ y h0 hy) hy
 have h:=scaleSum3511 A P 1035 34 _ _ y (scaleSum3511 A P 1033 2 _ _ y he h2)
   (scaleSum3511 A P 31 3 _ _ y hclear hraw)
 unfold callReserve3511 endCap3497
 exact le_trans A C _ _ _ h (mulMonoRight3479 A P _ _ _ (numMono2965 A P 1069 1100 (by decide)))

#print axioms callQuadraticReserve3511
end ATG.PAResearch.ROOT3511
