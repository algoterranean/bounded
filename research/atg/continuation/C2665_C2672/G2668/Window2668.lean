import Std
namespace ATG.G2668

def total : List (Nat×Nat) → Nat
  | [] => 0
  | (c,x)::xs => c*x+total xs
def weight : List (Nat×Nat) → Nat
  | [] => 0
  | (c,_)::xs => c+weight xs
def high (Q : Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (c,x)::xs => c*(x/Q)+high Q xs
def low (Q : Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (c,x)::xs => c*(x%Q)+low Q xs

theorem split_total (Q : Nat) (xs : List (Nat×Nat)) :
    total xs=Q*high Q xs+low Q xs := by
  induction xs with
  | nil => simp [total,high,low]
  | cons cx xs ih =>
    rcases cx with ⟨c,x⟩
    simp only [total,high,low]
    have hx:x=Q*(x/Q)+x%Q:=by have :=Nat.mod_add_div x Q;omega
    calc
      c*x+total xs = c*(Q*(x/Q)+x%Q)+(Q*high Q xs+low Q xs) := by
        rw [←hx,←ih]
      _ = Q*(c*(x/Q)+high Q xs)+(c*(x%Q)+low Q xs) := by
        simp only [Nat.mul_add]
        ac_rfl

theorem low_bound (Q : Nat) (xs : List (Nat×Nat)) (hQ:0<Q) :
    low Q xs≤Q*weight xs := by
  induction xs with
  | nil => simp [low,weight]
  | cons cx xs ih =>
    rcases cx with ⟨c,x⟩
    simp only [low,weight,Nat.mul_add]
    have h := Nat.mul_le_mul_left c (Nat.le_of_lt (Nat.mod_lt x hQ))
    rw [Nat.mul_comm c Q] at h
    omega

theorem small_carry (Q : Nat) (xs : List (Nat×Nat)) (hQ:0<Q) :
    low Q xs /Q ≤ weight xs := by
  exact (Nat.div_le_iff_le_mul hQ).mpr (by
    have h:=low_bound Q xs hQ
    rw [Nat.mul_comm Q (weight xs)] at h
    omega)

theorem floor_total (Q : Nat) (xs : List (Nat×Nat)) (hQ : 0<Q) :
    total xs /Q = high Q xs + low Q xs /Q := by
  rw [split_total Q xs,Nat.add_comm,Nat.add_mul_div_left _ _ hQ,Nat.add_comm]

theorem floor_add (Q a b : Nat) (hQ:0<Q) :
    (a+b)/Q=a/Q+b/Q+(a%Q+b%Q)/Q := by
  have ha:a=Q*(a/Q)+a%Q:=by have :=Nat.mod_add_div a Q;omega
  have hb:b=Q*(b/Q)+b%Q:=by have :=Nat.mod_add_div b Q;omega
  have h:a+b=(a%Q+b%Q)+Q*(a/Q+b/Q):=by rw [Nat.mul_add];omega
  rw [h,Nat.add_mul_div_left _ _ hQ]
  omega

theorem one_carry (Q a b:Nat) (hQ:0<Q) :
    (a%Q+b%Q)/Q≤1 := by
  have ha:=Nat.mod_lt a hQ
  have hb:=Nat.mod_lt b hQ
  exact (Nat.div_le_iff_le_mul hQ).mpr (by omega)

theorem floor_mul (Q D v : Nat) (hQ:0<Q) :
    (D*v)/Q=D*(v/Q)+(D*(v%Q))/Q := by
  have hv:v=Q*(v/Q)+v%Q:=by have := Nat.mod_add_div v Q;omega
  have he:D*v=D*(v%Q)+Q*(D*(v/Q)):=by
    calc
      D*v = D*(Q*(v/Q)+v%Q) := by rw [←hv]
      _ = _ := by simp only [Nat.mul_add];ac_rfl
  rw [he,Nat.add_mul_div_left _ _ hQ,Nat.add_comm]

theorem denom_carry (Q D v:Nat) (hQ:0<Q) (hD:0<D) :
    D*(v%Q)/Q<D := by
  exact (Nat.div_lt_iff_lt_mul hQ).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt v hQ) hD)

/-- Positive and negative signed sparse terms are split into two ordinary
weighted lists. The exact natural equation avoids a sign/truncation error.
No assumption that the intermediate shifted numerator is short. -/
theorem actual_window_identity (Q D X Y:Nat)
    (pos neg:List (Nat×Nat)) (hQ:0<Q)
    (h:total pos=D*(X*Y)+total neg) :
    D*((X*Y)/Q)+ D*((X*Y)%Q)/Q + high Q neg +low Q neg/Q+
      ((D*(X*Y))%Q+(total neg)%Q)/Q
      = high Q pos+low Q pos/Q := by
  have he:=congrArg (fun n:Nat=>n/Q) h
  change total pos/Q=(D*(X*Y)+total neg)/Q at he
  rw [floor_total Q pos hQ,floor_add Q (D*(X*Y)) (total neg) hQ,
      floor_mul Q D (X*Y) hQ,floor_total Q neg hQ] at he
  omega

/-- Each shifted term needs just the actual requested l-bit local window,
zero padded when the shift enters that window. -/
theorem shift_high_late (X e t l : Nat) (h:e≤t) :
    ((2^e*X)/2^t)%2^l=(X/2^(t-e))%2^l := by
  have hd:2^t=2^e*2^(t-e):=by
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [hd,←Nat.div_div_eq_div_mul,Nat.mul_comm (2^e) X,
    Nat.mul_div_cancel _ (Nat.two_pow_pos e)]

theorem shift_high_early (X e t l:Nat) (h:t≤e) :
    ((2^e*X)/2^t)%2^l=(2^(e-t)*X)%2^l := by
  have hd:2^e=2^(e-t)*2^t:=by
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [hd,Nat.mul_right_comm (2^(e-t)) (2^t) X,
    Nat.mul_div_cancel _ (Nat.two_pow_pos t)]

#print axioms split_total
#print axioms low_bound
#print axioms small_carry
#print axioms floor_total
#print axioms floor_add
#print axioms one_carry
#print axioms floor_mul
#print axioms denom_carry
#print axioms actual_window_identity
#print axioms shift_high_late
#print axioms shift_high_early
end ATG.G2668
