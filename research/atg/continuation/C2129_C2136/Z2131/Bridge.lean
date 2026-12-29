import Std
namespace Z2131
theorem xor_cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> decide
theorem and_distrib (a b c : Bool) :
    (Bool.xor a b && c) = Bool.xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem and_idem (a : Bool) : (a && a)=a := by cases a <;> decide
theorem and_move (a b c : Bool) : ((a && b) && c)=((a && c) && b) := by
  cases a <;> cases b <;> cases c <;> decide
theorem guard_zero_sum (G : Prop) (a b : Bool)
    (ha : G → a=false) (hb : G → b=false) : G → Bool.xor a b=false :=
  fun h => by rw [ha h,hb h]; decide
theorem guard_zero_prod (G : Prop) (a b : Bool)
    (ha : G → a=false) : G → (a && b)=false :=
  fun h => by rw [ha h]; rfl
theorem guard_substitution (G : Prop) (a b c d : Bool)
    (ha : G → a=b) (hc : G → c=d) : G → (a && c)=(b && d) :=
  fun h => by rw [ha h,hc h]
theorem root_zero_one (G : Prop) (h : G → true=false) : ¬G :=
  fun g => Bool.noConfusion (h g)
#print axioms xor_cancel
#print axioms and_distrib
#print axioms and_idem
#print axioms and_move
#print axioms guard_zero_sum
#print axioms guard_zero_prod
#print axioms guard_substitution
#print axioms root_zero_one
end Z2131
