import Std
namespace Z1827
def radix (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x*base^xs.length + radix base xs

theorem radix_bound (base : Nat) (hbase : 0 < base) (xs : List Nat)
    (h : ∀ x ∈ xs, x < base) : radix base xs < base^xs.length := by
  induction xs with
  | nil => simp [radix]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have hp : 0 < base^xs.length := Nat.pow_pos hbase
    have hm := Nat.mul_le_mul_right (base^xs.length) (show x+1 ≤ base by omega)
    simp only [radix, List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [Nat.mul_comm (base ^ xs.length) base]
    omega

theorem reset_progress (base x : Nat) (hbase : 0 < base) (old new : List Nat)
    (hlen : old.length = new.length) (ho : ∀ y ∈ old, y < base) :
    radix base (x::old) < radix base ((x+1)::new) := by
  have hb := radix_bound base hbase old ho
  simp only [radix]
  rw [← hlen, Nat.add_mul, Nat.one_mul]
  omega

theorem actual_local_projection {F W G V : Type}
    (Val : F → W → Prop) (LocalVal : G → V → Prop)
    (f : F) (w : W) (g : G) (proj : W → V)
    (valid : Val f w) (sound : Val f w → LocalVal g (proj w)) :
    LocalVal g (proj w) := sound valid

theorem row_leaf {A G W S : Type}
    (Selected : A → G) (Signed : G → S → Prop) (Val : G → W → Prop)
    (a : A) (w : W) (s : S)
    (hw : Val (Selected a) w) (hs : Signed (Selected a) s)
    (safe : ∀ g w s, Val g w → Signed g s → False) : False :=
  safe _ _ _ hw hs

#print axioms radix_bound
#print axioms reset_progress
#print axioms actual_local_projection
#print axioms row_leaf
end Z1827
