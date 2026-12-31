import MacroCost3511
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3479 ATG.PAResearch.D3452
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Arithmetic for exact path: 3*r+4 seek setup, 16*col skip, 4 hit/write,
-- 1 move-start, <=31 move/clamp, then actual rewind of length stop+2.
include P in
theorem writePhaseCap3511(t cols col stop:A.α)(r m:Nat)
 (hr:r<5)(hm:m≤31)(hc:ltP A col cols)(hs:leP A stop (gridEnd3452 A P cols)):
 leP A
 (A.succ (A.add (A.add (A.succ (A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) col)) (num M 4))) (num M m)) (A.succ stop)))
 (A.add t (writeBudget3511 A P cols)):=by
 have hconst:leP A (num M (3*r+4+4+1+m)) (num M 52):=numMono2965 A P _ _ (by omega)
 have he:A.succ (A.add (A.add (A.succ (A.add (A.add (A.add t (num M (3*r+4))) (A.mul (num M 16) col)) (num M 4))) (num M m)) (A.succ stop))=
   A.add t (A.add (A.add (num M (3*r+4+4+1+m)) (A.mul (num M 16) col)) (A.add stop (num M 2))):=by
   have hcomm(a b c:A.α):A.add a (A.add b c)=A.add b (A.add a c):=by
     rw [←add_assoc A C,add_comm A C a b,add_assoc A C]
   have h1:num M 1=oneA A:=zero_add A C _
   have h2:num M 2=A.add (num M 1) (num M 1):=numAdd2973 A P 1 1
   simp only [←add_one A C,numAdd2973 A P,h1,h2,add_assoc A C,add_comm A C,hcomm]
 rw [he]
 unfold writeBudget3511
 exact addMono3479 A P _ _ _ _ (le_refl A C _)
   (addMono3479 A P _ _ _ _ (addMono3479 A P _ _ _ _ hconst (mul_mono_left A C _ _ _ (lt_le A _ _ hc)))
     (addMono3479 A P _ _ _ _ hs (le_refl A C _)))

#print axioms writePhaseCap3511
end ATG.PAResearch.ROOT3511
