namespace ROOT2191
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044
noncomputable section
def packN (B : Nat) (xs : List Nat) : Nat :=
 xs.foldr (fun v a => v+B*a) 0
theorem numeral_value {n : Nat} (k : Nat) (x : Args n) :
    evalTerm (cn k) x=k := by
 induction k with
 | zero => rfl
 | succ k ih => change evalTerm (cn k) x+1=k+1;rw [ih]
theorem pack_value {n : Nat} (c : Term n) (fs : List (Term n)) (x : Args n) :
    evalTerm (packT c fs) x = packN (2^(evalTerm c x).size) (fs.map (fun t=>evalTerm t x)) := by
 induction fs with
 | nil => rfl
 | cons f fs ih =>
   change evalTerm f x + ATG.BinaryPVCut.smash (evalTerm c x) 1 * evalTerm (packT c fs) x =
      evalTerm f x + 2^(evalTerm c x).size * packN (2^(evalTerm c x).size) (fs.map (fun t=>evalTerm t x))
   rw [ih,isolatedLaws.smash,isolatedLaws.size1,Nat.mul_one]
theorem field_value {n : Nat} (c a : Term n) (i : Nat) (x : Args n) :
    evalTerm (field c a i) x =
      (evalTerm a x / 2^((evalTerm c x).size * i)) % 2^(evalTerm c x).size := by
 unfold field
 rw [slice_exact isolatedLaws,numeral_value]
theorem pack_head (B a t : Nat) (h : a < B) :
    (a+B*t)%B=a := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem pack_tail (B a t : Nat) (h : a<B) :
    (a+B*t)/B=t := by
 have hb : 0<B := by omega
 rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h,Nat.zero_add]
theorem pack_digit_rec (B a t i : Nat) (h : a<B) :
    ((a+B*t)/B^(i+1))%B = (t/B^i)%B := by
 rw [Nat.pow_succ,Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul,pack_tail B a t h]
-- Directly the numeric recovery of every bounded state field, not a
-- probabilistic or assumed packing identity.
theorem pack_digit (B : Nat) (xs : List Nat) (i : Nat)
    (h : ∀ x∈xs, x<B) (hi : i<xs.length) :
    (packN B xs / B^i)%B = xs[i] := by
 induction xs generalizing i with
 | nil => simp at hi
 | cons a t ih =>
   have ha := h a (by simp)
   cases i with
   | zero =>
     change ((a+B*packN B t)/1)%B=a
     simpa using pack_head B a (packN B t) ha
   | succ i =>
     have hti : i<t.length := by simp at hi;omega
     change ((a+B*packN B t)/B^(i+1))%B=t[i]'hti
     rw [pack_digit_rec B a (packN B t) i ha]
     exact ih i (fun x hx=>h x (by simp [hx])) (by simp at hi;omega)
#print axioms numeral_value
#print axioms pack_value
#print axioms field_value
#print axioms pack_head
#print axioms pack_tail
#print axioms pack_digit_rec
#print axioms pack_digit
end
end ROOT2191
