import Std
namespace ATG.Defect3162

-- ST normalized copies: m equations e+a, derivative variables
-- d=4a+b where b counts original variables with ≥2 occurrences.
def M (e a : Nat) := e+a
def D (a b : Nat) := 4*a+b
def K (e a b : Nat) := 2*M e a+D a b
def N (e a : Nat) := 3*M e a
def C (a b : Nat) := D a b+1

theorem row_defect (e a b : Nat) (ha:e≤a) :
    K e a b-N e a=3*a-e+b := by
  unfold K N M D
  omega

theorem row_defect_lower (e a b : Nat) (ha:e≤a) :
    2*e≤K e a b-N e a := by
  unfold K N M D
  omega

theorem slice_defect (e a b : Nat) (h:0<e+a) :
    K e a b-C a b=2*(e+a)-1 := by
  unfold K C M D
  omega

theorem pad_defect (k r q s : Nat) (hr:r≤k)(hs:s≤q) :
    k-r≤k+q-(r+s) := by omega

theorem diagonal_pad_exact (k r q : Nat) :
    k+q-(r+q)=k-r := by omega

theorem restriction_defect (k r s : Nat)(h:s≤r) :
    k-r≤k-s := by omega

theorem tensor_defect_scale (k r q : Nat) :
    k*q-r*q=(k-r)*q := by
  by_cases h:r≤k
  · exact (Nat.sub_mul k r q).symm
  · have h' : k≤r := by omega
    simp [Nat.sub_eq_zero_of_le h',Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right q h')]

theorem tensor_defect_lower (k r q s : Nat)(hs:s≤q) :
    (k-r)*q≤k*q-r*s := by
  rw [←tensor_defect_scale]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r hs) _

#print axioms row_defect
#print axioms row_defect_lower
#print axioms slice_defect
#print axioms pad_defect
#print axioms diagonal_pad_exact
#print axioms restriction_defect
#print axioms tensor_defect_scale
#print axioms tensor_defect_lower
end ATG.Defect3162
