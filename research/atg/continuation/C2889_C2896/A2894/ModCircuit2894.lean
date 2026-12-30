import Std
namespace ATG.ModCircuit2894

-- Restoring division with a paid next binary digit. Quotient and remainder
-- wires are explicit; all intermediate arithmetic exact.
def divStep (p q r b : Nat) : Nat × Nat :=
    if 2*r+b < p then (2*q,2*r+b) else (2*q+1,2*r+b-p)

theorem divStepValid (p q r x b : Nat) (hp : 0<p)
    (hr : r<p) (hb : b≤1) (hx : x=p*q+r) :
    let st := divStep p q r b
    2*x+b=p*st.1+st.2 ∧ st.2<p := by
  dsimp [divStep]
  split
  · rename_i h
    subst x
    simp only [Nat.mul_add, Nat.mul_comm 2, ←Nat.mul_assoc]
    omega
  · rename_i h
    subst x
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2, ←Nat.mul_assoc]
    omega

def addM (p a b : Nat) := (a+b)%p
def mulM (p a b : Nat) := (a*b)%p

theorem addAssoc (p a b c : Nat) :
    addM p (addM p a b) c = addM p a (addM p b c) := by
  unfold addM
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem mulAssoc (p a b c : Nat) :
    mulM p (mulM p a b) c = mulM p a (mulM p b c) := by
  unfold mulM
  calc
    ((a*b)%p*c)%p = (a*b*c)%p := by
      rw [Nat.mul_mod ((a*b)%p),Nat.mod_mod,←Nat.mul_mod]
    _ = (a*(b*c))%p := by rw [Nat.mul_assoc]
    _ = (a*((b*c)%p))%p := by
      rw [Nat.mul_mod a ((b*c)%p), Nat.mod_mod, ←Nat.mul_mod]

theorem distrib (p a b c : Nat) :
    mulM p a (addM p b c) = addM p (mulM p a b) (mulM p a c) := by
  unfold mulM addM
  rw [Nat.mul_mod a ((b+c)%p),Nat.mod_mod,←Nat.mul_mod,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

-- A fixed local Horner/convolution equation; no general PIT.
theorem linearConvolution (p a b c d z : Nat) :
    mulM p (addM p a (mulM p b z)) (addM p c (mulM p d z)) =
      addM p (mulM p a c)
        (addM p (mulM p (addM p (mulM p a d) (mulM p b c)) z)
          (mulM p (mulM p b d) (mulM p z z))) := by
  unfold mulM addM
  have h : (a+b*z)*(c+d*z)= a*c+((a*d+b*c)*z + (b*d)*(z*z)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have hm (x y : Nat) : (x%p*y)%p=(x*y)%p := by
    rw [Nat.mul_mod (x%p),Nat.mod_mod,←Nat.mul_mod]
  have hn (x y : Nat) : (x*(y%p))%p=(x*y)%p := by
    rw [Nat.mul_mod x (y%p),Nat.mod_mod,←Nat.mul_mod]
  simp only [Nat.mod_add_mod,Nat.add_mod_mod,hm,hn]
  rw [h]

#print axioms divStepValid
#print axioms addAssoc
#print axioms mulAssoc
#print axioms distrib
#print axioms linearConvolution
end ATG.ModCircuit2894
