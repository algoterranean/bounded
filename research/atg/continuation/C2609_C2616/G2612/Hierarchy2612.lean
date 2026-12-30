import Std
namespace ATG.G2612
def E (x : Nat) : Nat := 2^x
def orb (x : Nat) : Nat→Nat
  | 0 => x
  | h+1 => orb (E x) h
theorem E_gt (x : Nat) : x<E x := by
  unfold E
  induction x with
  | zero => simp
  | succ x ih => rw [Nat.pow_succ]; omega
theorem orb_add (x i j : Nat) : orb x (i+j)=orb (orb x i) j := by
  induction i generalizing x with
  | zero => simp [orb]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (E x)
theorem orb_ge (x n : Nat) : x≤orb x n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl x
  | succ n ih =>
    exact Nat.le_trans (Nat.le_of_lt (E_gt x)) (ih (E x))
theorem orb_mono_count (x i j : Nat) (h:i≤j) : orb x i≤orb x j := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [orb_add];exact orb_ge _ _
theorem E_double (x : Nat) (hx:1≤x) : 2*x≤E x := by
  unfold E
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h:x=0
    · subst x;decide
    rw [Nat.pow_succ]
    have hh:=ih (by omega)
    omega
theorem orbit_power_lower (x n : Nat) : 2^n≤orb x (n+1) := by
  induction n with
  | zero =>
    have hh := Nat.two_pow_pos x
    simpa [orb,E] using hh
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by omega,orb_add]
    change 2^(n+1)≤E (orb x (n+1))
    have hp:=Nat.two_pow_pos n
    rw [Nat.pow_succ]
    have hd:=E_double (orb x (n+1)) (by omega)
    omega
/-- A trace returns final value and exact number of E leaves. -/
abbrev Trace := Nat×Nat
def repeatTrace (f : Nat→Trace) : Nat→Nat→Trace
  | 0,x => (x,0)
  | n+1,x =>
    let a:=f x
    let b:=repeatTrace f n a.1
    (b.1,a.2+b.2)
def trace : Nat→Nat→Trace
  | 0,x => (E x,1)
  | k+1,x => repeatTrace (trace k) (x+2) x
theorem repeat_exact (f : Nat→Trace)
    (hf:∀ x,(f x).1=orb x (f x).2) (n x : Nat) :
    (repeatTrace f n x).1=orb x (repeatTrace f n x).2 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [repeatTrace]
    rw [orb_add,←hf x];exact ih _
theorem trace_orbit (k x : Nat) : (trace k x).1=orb x (trace k x).2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact repeat_exact _ ih _ _
theorem repeat_count_bound (f : Nat→Trace) (q : Nat)
    (hf:∀ x,q≤(f x).2) (n x : Nat) :
    n*q≤(repeatTrace f n x).2 := by
  induction n generalizing x with
  | zero => simp [repeatTrace]
  | succ n ih =>
    simp only [repeatTrace,Nat.succ_mul]
    have ha:=hf x
    have hb:=ih (f x).1
    omega
theorem trace_count_bound (k x : Nat) : 2^k≤(trace k x).2 := by
  induction k generalizing x with
  | zero => simp [trace]
  | succ k ih =>
    rw [Nat.pow_succ]
    have h:=repeat_count_bound (trace k) (2^k) ih (x+2) x
    have h2 : 2*2^k≤(x+2)*2^k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (by omega : 2^k*2≤(x+2)*2^k) h
def Q (r k x : Nat) : Nat := orb x ((trace k x).2-r)
def towerPeel (r h x : Nat) : Nat := orb x (h-r)
theorem peel_length_cases (ell : Nat→Nat) (he:∀ x,ell (E x)=x+1) (r k x : Nat) :
    ell (Q r k x)=ell x ∨ ell (Q r k x)=Q (r+1) k x+1 := by
  unfold Q
  by_cases h:(trace k x).2≤r
  · left
    rw [Nat.sub_eq_zero_of_le h]
    rfl
  · right
    rw [show (trace k x).2-r=((trace k x).2-(r+1))+1 by omega,orb_add]
    exact he _
theorem tower_peel_length_cases (ell : Nat→Nat) (he:∀ x,ell (E x)=x+1) (r h x : Nat) :
    ell (towerPeel r h x)=ell x ∨ ell (towerPeel r h x)=towerPeel (r+1) h x+1 := by
  unfold towerPeel
  by_cases hh:h≤r
  · left;rw [Nat.sub_eq_zero_of_le hh];rfl
  · right;rw [show h-r=(h-(r+1))+1 by omega,orb_add];exact he _
#print axioms orbit_power_lower
#print axioms trace_orbit
#print axioms trace_count_bound
#print axioms peel_length_cases
#print axioms tower_peel_length_cases
end ATG.G2612
