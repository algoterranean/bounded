import Std
namespace R2249

def numerator (p x : Int) : Nat → Int
| 0 => 1
| k+1 => numerator p x k * (x-p^(k+1))

def triangular : Nat → Nat
| 0 => 0
| k+1 => triangular k + (k+1)

theorem root_factor (p : Int) (h k : Nat) (hh : 0<h) (hk : h≤k) :
    numerator p (p^h) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [numerator]
    by_cases h' : h≤k
    · rw [ih h',Int.zero_mul]
    · have e : h=k+1 := by omega
      rw [e,Int.sub_self,Int.mul_zero]

theorem diff_power (p : Int) (i h : Nat) (hi : i≤h) :
    p^h-p^i = p^i*(p^(h-i)-1) := by
  have e : h=i+(h-i) := by omega
  have hv : p^h = p^i*p^(h-i) := (congrArg (p^·) e).trans (Int.pow_add p i (h-i))
  rw [hv,Int.mul_sub,Int.mul_one]

theorem numerator_div (p : Int) (h k : Nat) (hk : k≤h) :
    ∃ c : Int, numerator p (p^h) k = p^(triangular k)*c := by
  induction k with
  | zero => exact ⟨1, by simp [numerator,triangular]⟩
  | succ k ih =>
    obtain ⟨c,hc⟩:=ih (by omega)
    refine ⟨c*(p^(h-(k+1))-1),?_⟩
    rw [numerator,hc,diff_power p (k+1) h hk,triangular,Int.pow_add p (triangular k) (k+1)]
    ac_rfl

theorem high_precision (p : Int) (h k s : Nat) (hh : 0<h)
    (hs : s≤triangular k) : ∃ c : Int, numerator p (p^h) k = p^s*c := by
  by_cases hk : h≤k
  · exact ⟨0, by rw [root_factor p h k hh hk,Int.mul_zero]⟩
  · obtain ⟨c,hc⟩:=numerator_div p h k (by omega)
    refine ⟨p^(triangular k-s)*c,?_⟩
    have he:triangular k=s+(triangular k-s):=by omega
    rw [hc]
    have hv:p^(triangular k)=p^s*p^(triangular k-s):=(congrArg (p^·) he).trans (Int.pow_add p s (triangular k-s))
    rw [hv, Int.mul_assoc]

theorem normalized_one (p : Int) (k : Nat) (hp : 1<p) :
    numerator p 1 k % p = 1 := by
  induction k with
  | zero =>
    simp only [numerator]
    exact Int.emod_eq_of_lt (by decide) hp
  | succ k ih =>
    have pow0 : p^(k+1)%p = 0 := by
      rw [Int.pow_succ,Int.mul_comm (p^k) p,Int.mul_emod_right]
    rw [numerator,Int.mul_emod,ih,Int.sub_emod,pow0]
    have h1 : (1:Int)%p=1:=Int.emod_eq_of_lt (by decide) hp
    simp [h1]

theorem combined_kernel (p : Nat) (h d : Nat) :
  (p^h)^d = p^(h*d) := by rw [Nat.pow_mul]

theorem conserved_split (a b c : Int) (h : a+b+c=0) : a+b = -c := by omega

#print axioms root_factor
#print axioms diff_power
#print axioms numerator_div
#print axioms high_precision
#print axioms normalized_one
#print axioms combined_kernel
#print axioms conserved_split
end R2249
