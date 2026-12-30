import Std
namespace R2201
def w (m a b:Int):Int := (m-a)^2+2*a*b
def totalW (m x y z:Int):Int := w m x y+w m y z+w m z x
def gap (m x y z:Int):Int := (x+y+z-m)^2
theorem square_identity (m x y z:Int):totalW m x y z=2*m^2+gap m x y z := by
  unfold totalW w gap
  grind
theorem gap_nonneg (m x y z:Int):0≤gap m x y z := by
  unfold gap
  rw [Int.pow_succ,Int.pow_one]
  rcases Int.le_total 0 (x+y+z-m) with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
theorem gap_zero (m x y z:Int):gap m x y z=0 ↔ x+y+z=m := by
  unfold gap
  rw [Int.pow_succ,Int.pow_one,Int.mul_eq_zero]
  omega
theorem square_min (m x y z:Int):2*m^2≤totalW m x y z := by
  rw [square_identity]; have h:=gap_nonneg m x y z; omega
theorem square_min_exact (m x y z:Int):totalW m x y z=2*m^2 ↔ x+y+z=m := by
  rw [square_identity,←gap_zero m x y z]; omega
structure Digit where
  x : Int
  y : Int
  z : Int

def sumWeight (m:Int):List Digit→Int
| [] => 0
| a::l => totalW m a.x a.y a.z+sumWeight m l
def sumGap (m:Int):List Digit→Int
| []=>0
| a::l=>gap m a.x a.y a.z+sumGap m l
theorem sum_identity (m:Int)(l:List Digit):
    sumWeight m l=2*m^2*(Int.ofNat l.length)+sumGap m l := by
  induction l with
  | nil => simp [sumWeight,sumGap]
  | cons a l ih =>
    simp only [sumWeight,sumGap,List.length_cons,square_identity,ih]
    change 2*m^2+gap m a.x a.y a.z+(2*m^2*(Int.ofNat l.length)+sumGap m l)=2*m^2*((l.length+1:Nat):Int)+(gap m a.x a.y a.z+sumGap m l)
    rw [Int.natCast_succ]
    grind
theorem sum_gap_nonneg (m:Int)(l:List Digit):0≤sumGap m l := by
  induction l with
  | nil => simp [sumGap]
  | cons a l ih =>
    have h:=gap_nonneg m a.x a.y a.z
    simp only [sumGap]; omega
theorem sum_gap_zero (m:Int)(l:List Digit):sumGap m l=0 ↔ ∀ a∈l,a.x+a.y+a.z=m := by
  induction l with
  | nil=> simp [sumGap]
  | cons a l ih =>
    simp only [sumGap,List.mem_cons,forall_eq_or_imp]
    have h:=gap_nonneg m a.x a.y a.z
    have h2:=sum_gap_nonneg m l
    rw [←gap_zero m a.x a.y a.z,←ih]
    omega
theorem digitwise_min (m:Int)(l:List Digit):2*m^2*(Int.ofNat l.length)≤sumWeight m l := by
  rw [sum_identity]; have h:=sum_gap_nonneg m l; omega
theorem digitwise_exact (m:Int)(l:List Digit):
    sumWeight m l=2*m^2*(Int.ofNat l.length) ↔ ∀ a∈l,a.x+a.y+a.z=m := by
  rw [sum_identity,←sum_gap_zero]; omega
-- At the minimum every adjacent pair determines the missing bit.
theorem label_match (m x y z p q r:Int)
    (h0:x+y+z=m) (h1:p=m-y-z) (h2:q=m-z-x)
    (h3:r=m-x-y) : p=x ∧ q=y ∧ r=z := by omega
-- Binary-digit map valid: complement is in [0,2] and the local weight is
-- bounded by 8 for all available edge digit values.
theorem complement_range (x y:Int)(hx:0≤x∧x≤1)(hy:0≤y∧y≤1):
    0≤2-x-y ∧ 2-x-y≤2 := by omega
theorem binary_weight_degree (x y z:Int)(hx:0≤x∧x≤1)(hy:0≤y∧y≤1)
    (hz:0≤z∧z≤2):8≤totalW 2 x y z ∧ totalW 2 x y z≤12 := by
  rw [square_identity]
  unfold gap
  have h:x+y+z-2=-2∨x+y+z-2=-1∨x+y+z-2=0∨x+y+z-2=1∨x+y+z-2=2:=by omega
  rcases h with h|h|h|h|h <;> rw [h] <;> decide

#print axioms square_identity
#print axioms gap_nonneg
#print axioms gap_zero
#print axioms square_min
#print axioms square_min_exact
#print axioms sum_identity
#print axioms sum_gap_nonneg
#print axioms sum_gap_zero
#print axioms digitwise_min
#print axioms digitwise_exact
#print axioms label_match
#print axioms complement_range
#print axioms binary_weight_degree
end R2201
