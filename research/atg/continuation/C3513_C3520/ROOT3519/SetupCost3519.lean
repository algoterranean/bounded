import MacroCost3511
import GrammarHorizon3443
namespace ATG.PAResearch.ROOT3519
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3443 ATG.PAResearch.A3417 ATG.PAResearch.A3425
open ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3511
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem scaleOne3519(a x:A.α)(h:leP A a x):leP A a (A.mul (num M 1) x):=by
 rw [show num M 1=oneA A from zero_add A C _,mul_comm A C,show oneA A=A.succ A.zero from rfl,mul_one A C]
 exact h

include P in
theorem scaleProduct3519(k l:Nat)(a b x y:A.α)
 (ha:leP A a (A.mul (num M k) x))(hb:leP A b (A.mul (num M l) y)):
 leP A (A.mul a b) (A.mul (num M (k*l)) (A.mul x y)):=by
 have he:A.mul (A.mul (num M k) x) (A.mul (num M l) y)=A.mul (num M (k*l)) (A.mul x y):=by
   rw [numMul2981 A P]
   letI:Std.Associative A.mul:=⟨mul_assoc A C⟩
   letI:Std.Commutative A.mul:=⟨mul_comm A C⟩
   ac_rfl
 rw [←he]
 exact mulMono3479 A P _ _ _ _ ha hb

-- Real grammar width/token/input-copy setup horizon, not an abstract
-- machine-time proxy. Quadratic in the original physical length bound.
include P in
theorem setupCost3519(N n x:A.α)
 (hN:leP A N x)(hn:leP A n x)(hx:leP A (oneA A) x)
 (he:n=A.mul N (num M 3)):
 leP A (grammarSetupBound3443 A P N) (A.mul (num M 18) (A.mul x x)):=by
 let y:=A.mul x x
 have hxy:leP A x y:=by
   have h:=mul_mono_left A C (oneA A) x x hx
   change leP A (A.mul x (A.succ A.zero)) y at h
   rwa [mul_one A C] at h
 have hy:=le_trans A C _ _ _ hx hxy
 have hN1:=scaleOne3519 A P N x hN
 have hN2:=scaleSucc3511 A P 1 N x hN1 hx
 have hN3:=scaleSucc3511 A P 2 _ x hN2 hx
 have hN4:=scaleSucc3511 A P 3 _ x hN3 hx
 have hN5:=scaleSucc3511 A P 4 _ x hN4 hx
 have hprod:=scaleProduct3519 A P 2 5 _ _ x x hN2 hN5
 have hp:leP A (paidRow A (A.succ N) (tokenBudget A N)) (A.mul (num M 11) y):=by
   unfold paidRow tokenBudget
   exact scaleSucc3511 A P 10 _ y hprod hy
 have hn1:=scaleOne3519 A P n y (le_trans A C _ _ _ hn hxy)
 have hn2:=scaleSucc3511 A P 1 _ y hn1 hy
 have hback:leP A (backTime A (paidRow A (A.succ N) (tokenBudget A N)) n) (A.mul (num M 14) y):=
   scaleSucc3511 A P 13 _ y (scaleSum3511 A P 11 2 _ _ y hp hn2) hy
 have hcopy:leP A (copyTime A (paidRow A (A.succ N) (tokenBudget A N)) n) (A.mul (num M 16) y):=
   scaleSucc3511 A P 15 _ y (scaleSum3511 A P 14 1 _ _ y hback hn1) hy
 unfold grammarSetupBound3443
 rw [←he]
 exact scaleSucc3511 A P 17 _ y (scaleSum3511 A P 16 1 _ _ y hcopy hn1) hy

#print axioms scaleOne3519
#print axioms scaleProduct3519
#print axioms setupCost3519
end ATG.PAResearch.ROOT3519
