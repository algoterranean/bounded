import Std
namespace ATG.G2308
theorem lower_precision (n b v : Nat) (hn : n≥2) (hb : b<v) :
    (n-1)*b+v+1≤n*v := by
  have h : (n-1)*(b+1)≤(n-1)*v :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  have hn' : n = (n-1)+1 := by omega
  have hh : n*v=(n-1)*v+v := by
    calc
      n*v = ((n-1)+1)*v := congrArg (fun t : Nat => t*v) hn'
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  rw [hh]
  omega

theorem lower_baseline (n a v : Nat) (hn : n≥2) (ha : a<v) :
    a+(n-2)*v+v+1≤n*v := by
  have hn' : n = (n-2)+2 := by omega
  have hh : n*v=(n-2)*v+2*v := by
    calc
      n*v = ((n-2)+2)*v := congrArg (fun t : Nat => t*v) hn'
      _ = _ := by rw [Nat.add_mul]
  rw [hh,Nat.two_mul]
  omega

theorem binary_sum (n r1 r2 : Nat) (h12 : r1≤r2) (h2 : r2≤n) :
    (r2-r1)+2*(n-r2)=2*n-r1-r2 := by omega

theorem binary_no_gap (n r1 r2 : Nat) (h12 : r1≤r2) (h2 : r2≤n)
    (h : (r2-r1)+2*(n-r2)≤n) : n≤r1+r2 := by omega

theorem width_subadditive_gap (n r q : Nat) (hn : n≤r+q) :
    n-q≤r := by omega

theorem profile_budget (n q b v : Nat) (hq : q≤n) (hb : b≤v+1)
    (a : Nat) (ha : a≥n-q) (han : a≤n) :
    a*b+(n-a)*(v+1)≤(n-q)*b+q*(v+1) := by
  have he : a = (n-q)+(a-(n-q)) := by omega
  have hf : q = (n-a)+(a-(n-q)) := by omega
  have ht := Nat.mul_le_mul_left (a-(n-q)) hb
  have hl : a*b=(n-q)*b+(a-(n-q))*b := by
    calc
      a*b = ((n-q)+(a-(n-q)))*b := congrArg (fun t : Nat => t*b) he
      _ = _ := by rw [Nat.add_mul]
  have hr : q*(v+1)=(n-a)*(v+1)+(a-(n-q))*(v+1) := by
    calc
      q*(v+1) = ((n-a)+(a-(n-q)))*(v+1) := congrArg (fun t : Nat => t*(v+1)) hf
      _ = _ := by rw [Nat.add_mul]
  rw [hl,hr]
  omega

#print axioms lower_precision
#print axioms lower_baseline
#print axioms binary_sum
#print axioms binary_no_gap
#print axioms width_subadditive_gap
#print axioms profile_budget
end ATG.G2308
