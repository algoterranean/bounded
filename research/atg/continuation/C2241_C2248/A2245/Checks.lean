import Std
namespace A2245
theorem block_zero {J B : Type} (r : J → J → B → Bool) (j : J) (u : B) :
 (r j j u ^^ (fun k v => r k k v) j u) = false := by
 change (r j j u ^^ r j j u) = false
 cases r j j u <;> decide
theorem shifted_equal (r z d : Bool) :
 ((r ^^ d) ^^ (z ^^ d)) = (r ^^ z) := by
 cases r <;> cases z <;> cases d <;> decide
def fill {S J B : Type} (owner : S → Option J) (r : J → S → B → Bool)
 (base : S → B → Bool) (s : S) (u : B) : Bool :=
 match owner s with
 | none => base s u
 | some j => r j s u
theorem matching_easy {S J B : Type} (owner : S → Option J)
 (r : J → S → B → Bool) (base : S → B → Bool)
 (j : J) (s : S) (u : B) (h : owner s = some j) :
 (r j s u ^^ fill owner r base s u) = false := by
 simp [fill,h]
theorem matching_pin {S J B : Type} (owner : S → Option J)
 (r : J → S → B → Bool) (base : S → B → Bool)
 (s : S) (u : B) (p : Bool) (hb : base s u = p)
 (h : ∀ j, owner s = some j → r j s u = p) :
 fill owner r base s u = p := by
 cases e : owner s with
 | none => simp [fill,e,hb]
 | some j => simp [fill,e,h j e]
theorem cover_bound (r a h c groups t s q u : Nat)
 (hr : r ≤ h*s+u) (hb : h*c+groups ≤ a)
 (hs : s ≤ c*q) (hu : u ≤ groups*t) (ht : t ≤ q) : r ≤ a*q := by
 calc
  r ≤ h*s+u := hr
  _ ≤ h*(c*q)+groups*q := Nat.add_le_add (Nat.mul_le_mul_left h hs)
    (Nat.le_trans hu (Nat.mul_le_mul_left groups ht))
  _ = (h*c+groups)*q := by rw [Nat.add_mul, Nat.mul_assoc]
  _ ≤ a*q := Nat.mul_le_mul_right q hb
#print axioms block_zero
#print axioms shifted_equal
#print axioms matching_easy
#print axioms matching_pin
#print axioms cover_bound
end A2245
