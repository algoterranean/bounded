import Std
namespace ATG.G2204

def B (t:Bool) (i j:Nat):Nat :=
 if i<5 ∧ j<5 then
   if t ∨ (i<3 ∧ j<3) then if i=j then 0 else 1
   else if i=j ∧ i≥3 then 1 else 0
 else 0

def count0(t:Bool):Nat := ([0,1,2,3,4].map fun i=>B t i 0).sum
theorem count0_eq(t:Bool):count0 t=2+2*t.toNat := by cases t <;> decide

def coeff (a b:Nat):Nat := count0 (decide (a ≠ b))
theorem coeff_eq(a b:Nat):coeff a b=if a=b then 2 else 4 := by
 by_cases h:a=b <;> simp[coeff,h,count0_eq]
theorem coeff_div2_parity(a b:Nat):(coeff a b/2)%2=if a=b then 1 else 0 := by
 rw[coeff_eq]
 split <;> decide
theorem coeff_baseline(t:Bool):count0 t=2+2*B t 3 0 := by cases t <;> decide

-- Integral scaled half-identity M=2J-I. A kernel vector has every coordinate
-- equal to twice the sum of its entries. Explicit arithmetic, no matrix lib.
theorem sum_const(xs:List Int)(v:Int)(h:∀x ∈ xs,x=v):
 xs.sum=(xs.length:Int)*v := by
 induction xs with
 | nil => simp
 | cons x xs ih =>
   have hx:=h x (by simp)
   have ht:∀ y∈xs,y=v := fun y hy=>h y (by simp[hy])
   simp only[List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
   rw[ih ht,hx,Int.add_comm]

theorem half_identity_kernel(xs:List Int)
 (h:∀x∈xs,x=2*xs.sum):∀x∈xs,x=0 := by
 have hsum:=sum_const xs (2*xs.sum) h
 have hk:(1-2*(xs.length:Int))*xs.sum=0 := by
   rw[Int.sub_mul,Int.one_mul]
   apply Int.sub_eq_zero.mpr
   calc
     xs.sum = (xs.length:Int)*(2*xs.sum) := hsum
     _ = ((xs.length:Int)*2)*xs.sum := by rw[Int.mul_assoc]
     _ = (2*(xs.length:Int))*xs.sum := by rw[Int.mul_comm (xs.length:Int) 2]
 have hn:1-2*(xs.length:Int)≠0 := by omega
 have hz:xs.sum=0 := (Int.mul_eq_zero.mp hk).resolve_left hn
 intro x hx
 rw[h x hx,hz]
 decide

-- The half-I modular signal for separated tuples is recovered by tensoring
-- the scaled parity numerators over F2 (represented here by arithmetic parity).
def flag (a b:Nat):Nat := coeff a b/2
theorem flag_parity(a b:Nat):flag a b%2=if a=b then 1 else 0 :=
 coeff_div2_parity a b

theorem productFlagParity(a b c d:Nat):
 (flag a b * flag c d)%2=if a=b ∧ c=d then 1 else 0 := by
 rw[Nat.mul_mod,flag_parity,flag_parity]
 by_cases h:a=b <;> by_cases k:c=d <;> simp[h,k]

#print axioms count0_eq
#print axioms coeff_eq
#print axioms coeff_div2_parity
#print axioms coeff_baseline
#print axioms sum_const
#print axioms half_identity_kernel
#print axioms flag_parity
#print axioms productFlagParity
end ATG.G2204
