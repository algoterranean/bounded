import Std
namespace ATG.AffineDivisibility2521

theorem lift_local (p V W P L Q : Int) (fac : V=W*P)
    (h : P*L=p*(P*Q)) : V*L=p*(V*Q) := by
  rw [fac]
  calc
    (W*P)*L = W*(P*L) := Int.mul_assoc _ _ _
    _ = W*(p*(P*Q)) := by rw [h]
    _ = p*((W*P)*Q) := by ac_rfl

structure Row where
  coeff : Int
  lhs : Int
  quotient : Int

def dotL : List Row→Int
  | []=>0
  | a::as=>a.coeff*a.lhs+dotL as
def dotQ : List Row→Int
  | []=>0
  | a::as=>a.coeff*a.quotient+dotQ as

theorem weighted_local_sum (p V : Int) (ls : List Row)
    (h : ∀ a∈ls, V*a.lhs=p*(V*a.quotient)) : V*dotL ls=p*(V*dotQ ls) := by
  induction ls with
  | nil => simp [dotL,dotQ]
  | cons a as ih =>
    have ha:=h a (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [dotL,dotQ,Int.mul_add]
    have hc : V*(a.coeff*a.lhs)=p*(V*(a.coeff*a.quotient)) := by
      calc
        V*(a.coeff*a.lhs)=a.coeff*(V*a.lhs) := by ac_rfl
        _=a.coeff*(p*(V*a.quotient)) := by rw [ha]
        _=p*(V*(a.coeff*a.quotient)) := by ac_rfl
    rw [hc,ht]

/-- General affine inconsistency combination: unlike the oriented charge
special case, nonzero affine coefficients may remain multiples of p. -/
theorem affine_divisibility (p V A : Int) (ls : List Row)
    (h : ∀ a∈ls, V*a.lhs=p*(V*a.quotient))
    (comb : dotL ls=p*A-1) : V=p*(V*(A-dotQ ls)) := by
  have hh:=weighted_local_sum p V ls h
  rw [comb,Int.mul_sub,Int.mul_one] at hh
  have ha : V*(p*A)=p*(V*A) := by ac_rfl
  rw [ha] at hh
  calc
    V=p*(V*A)-p*(V*dotQ ls) := by omega
    _=p*(V*(A-dotQ ls)) := by rw [Int.mul_sub,Int.mul_sub]

theorem idem_pow (V : Int) (idem : V*V=V) (k : Nat) (hk:0<k) : V^k=V := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [Int.pow_succ]; simp
    | succ k => rw [Int.pow_succ,ih (by omega),idem]

theorem amplify_divisibility (p V Q : Int) (div : V=p*Q) (idem : V*V=V)
    (k : Nat) (hk : 0<k) : V=p^k*Q^k := by
  calc
    V=V^k := (idem_pow V idem k hk).symm
    _=(p*Q)^k := by rw [← div]
    _=p^k*Q^k := Int.mul_pow

theorem amplified_weight_zero (p V Q w M : Int) (div : V=p*Q) (idem : V*V=V)
    (k : Nat) (hk : 0<k) (pay : M ∣ w^k*p^k) : (w^k*V)%M=0 := by
  rw [amplify_divisibility p V Q div idem k hk]
  have he : w^k*(p^k*Q^k)=(w^k*p^k)*Q^k := by ac_rfl
  rw [he]
  obtain ⟨a,ha⟩:=pay
  apply Int.emod_eq_zero_of_dvd
  exact ⟨a*Q^k,by rw [ha];ac_rfl⟩

#print axioms lift_local
#print axioms weighted_local_sum
#print axioms affine_divisibility
#print axioms idem_pow
#print axioms amplify_divisibility
#print axioms amplified_weight_zero
end ATG.AffineDivisibility2521
