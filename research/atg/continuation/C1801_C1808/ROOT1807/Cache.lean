import Std
namespace Root1807

def lexValue : List Nat → Nat
  | [] => 0
  | a :: xs => a * (3 ^ xs.length) + lexValue xs

theorem value_bound (xs : List Nat) (h : ∀ x ∈ xs, x < 3) :
    lexValue xs < 3 ^ xs.length := by
  induction xs with
  | nil => simp [lexValue]
  | cons a xs ih =>
    have ha : a < 3 := h a (by simp)
    have hx : ∀ x ∈ xs, x < 3 := fun x hm => h x (by simp [hm])
    have htail := ih hx
    simp only [lexValue, List.length_cons, Nat.pow_succ]
    have hp : 0 < 3 ^ xs.length := Nat.pow_pos (by decide : 0 < 3)
    have hm : a * (3 ^ xs.length) ≤ 2 * (3 ^ xs.length) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem digit_increase (a b old new power : Nat)
    (hab : a < b) (hold : old < power) :
    a * power + old < b * power + new := by
  have hmul : (a+1) * power ≤ b * power := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem unchanged_pre_lift (pre left right : List Nat)
    (hl : left.length = right.length) (h : lexValue left < lexValue right) :
    lexValue (pre ++ left) < lexValue (pre ++ right) := by
  induction pre with
  | nil => simpa
  | cons a xs ih =>
    simp only [List.cons_append, lexValue, List.length_append]
    rw [hl]
    exact Nat.add_lt_add_left ih _

theorem rank_update (pre tail later : List Nat) (a b : Nat)
    (hab : a < b) (hl : tail.length = later.length)
    (ht : ∀ x ∈ tail, x < 3) :
    lexValue (pre ++ a :: tail) < lexValue (pre ++ b :: later) := by
  apply unchanged_pre_lift pre (a::tail) (b::later)
  · simp [hl]
  · simp only [lexValue]
    rw [←hl]
    exact digit_increase a b _ _ _ hab (value_bound tail ht)

theorem finite_decoder_cover {W R : Type} (ws : List W) (dec : W → R)
    (w : W) (r : R) (hw : w ∈ ws) (hr : dec w = r) :
    r ∈ ws.map dec := by
  exact List.mem_map.mpr ⟨w,hw,hr⟩

#print axioms value_bound
#print axioms digit_increase
#print axioms unchanged_pre_lift
#print axioms rank_update
#print axioms finite_decoder_cover
end Root1807

namespace Root1807
def bucketValue (base : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => a * base^xs.length + bucketValue base xs

theorem bucket_tail_bound (base : Nat) (hb : 0 < base) (xs : List Nat)
    (h : ∀ x ∈ xs, x < base) : bucketValue base xs < base^xs.length := by
  induction xs with
  | nil => simp [bucketValue]
  | cons a xs ih =>
    have ha : a < base := h a (by simp)
    have htail := ih (fun x hm => h x (by simp [hm]))
    have hm : (a+1)*base^xs.length ≤ base*base^xs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    simp only [bucketValue,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (base^xs.length) base]
    omega

theorem bucket_update_first (base a b : Nat) (hb : 0 < base)
    (old new : List Nat) (hs : old.length = new.length)
    (h : ∀ x ∈ old, x < base) (hinc : a < b) :
    bucketValue base (a::old) < bucketValue base (b::new) := by
  simp only [bucketValue]
  rw [←hs]
  exact digit_increase a b _ _ _ hinc (bucket_tail_bound base hb old h)

#print axioms bucket_tail_bound
#print axioms bucket_update_first
end Root1807
