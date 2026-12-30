import Std
namespace A2237
theorem xor_translate (s z d : Bool) : ((s ^^ d) ^^ (z ^^ d)) = (s ^^ z) := by
 cases s <;> cases z <;> cases d <;> decide
theorem xor_easy (r r0 : Bool) : (r ^^ (r ^^ r0)) = r0 := by
 cases r <;> cases r0 <;> decide
theorem translate_word {n : Nat} (s z d : Fin n → Bool) :
 (fun i => (s i ^^ d i) ^^ (z i ^^ d i)) = (fun i => s i ^^ z i) := by
 funext i
 exact xor_translate (s i) (z i) (d i)
theorem verifier_transport {n : Nat} {P : Type} (V : (Fin n → Bool) → P → Prop)
 (s z d : Fin n → Bool) (p : P) (h : V (fun i => s i ^^ z i) p) :
 V (fun i => (s i ^^ d i) ^^ (z i ^^ d i)) p := by
 rw [translate_word]
 exact h
theorem gap_budget (r a h c u s q : Nat)
 (hr : r ≤ h*s+u) (hb : h*c+u ≤ a)
 (hs : s ≤ c*q) (hq : 1 ≤ q) : r ≤ a*q := by
 calc
  r ≤ h*s+u := hr
  _ ≤ h*(c*q)+u*q := Nat.add_le_add (Nat.mul_le_mul_left h hs) (by simpa using Nat.mul_le_mul_left u hq)
  _ = (h*c+u)*q := by rw [Nat.add_mul, Nat.mul_assoc]
  _ ≤ a*q := Nat.mul_le_mul_right q hb
theorem joint_gap (r a q : Nat) (loads sizes : List Nat)
 (h : (List.zipWith (· * ·) loads sizes).sum ≤ a*q)
 (hr : r ≤ (List.zipWith (· * ·) loads sizes).sum) : r ≤ a*q := Nat.le_trans hr h
#print axioms xor_translate
#print axioms xor_easy
#print axioms translate_word
#print axioms verifier_transport
#print axioms gap_budget
#print axioms joint_gap
end A2237
