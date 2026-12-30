import Std
namespace ATG.Extensional3042

-- Extensional query equality from a halting switch. This is a local
-- logical interface, not the external Rice/halting theorem.
theorem extensional_switch {P X : Type} (T : P → X)
    (same : P → P → Prop) (ext : ∀ p q, same p q → T p=T q)
    (p h f : P) (halt : Prop)
    (hno : ¬halt → same p h) (hyes : halt → same p f)
    (distinct : T h≠T f) :
    halt ↔ T p=T f := by
  constructor
  · intro hh
    exact ext _ _ (hyes hh)
  · intro he
    by_cases hh : halt
    · exact hh
    · exact False.elim (distinct ((ext _ _ (hno hh)).symm.trans he))

def bitsVal : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 2^xs.length else 0)+bitsVal xs

theorem bits_bound (xs : List Bool) : bitsVal xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [bitsVal,Nat.pow_succ] <;> omega

theorem flip_increases (head left right : List Bool)
    (sameLen : left.length=right.length) :
    bitsVal (head++false::left) < bitsVal (head++true::right) := by
  induction head with
  | nil =>
    simp only [List.nil_append,bitsVal, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
    have h := bits_bound left
    rw [sameLen] at h
    omega
  | cons x head ih =>
    simp only [List.cons_append,bitsVal,List.length_append,List.length_cons]
    rw [sameLen]
    exact Nat.add_lt_add_left ih _

#print axioms extensional_switch
#print axioms bits_bound
#print axioms flip_increases
end ATG.Extensional3042
