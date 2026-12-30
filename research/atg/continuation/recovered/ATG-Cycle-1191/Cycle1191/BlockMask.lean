import Std
set_option autoImplicit false
namespace Cycle1191

theorem mask_bit (z p : Bool) : Bool.xor (Bool.xor z p) p = z := by
  cases z <;> cases p <;> decide

theorem pivot_bit (r other : Bool) :
    Bool.xor (Bool.xor r other) other = r := mask_bit r other

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem support_upper (xs : List Int) (b : Int)
    (h : ∀ x ∈ xs, x ≤ b) : xs.sum ≤ b * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem support_pigeonhole (xs : List Int) (b : Int)
    (h : b*(xs.length : Int) < xs.sum) :
    ∃ x ∈ xs, b < x := by
  classical
  by_cases he : ∃ x ∈ xs, b < x
  · exact he
  · apply False.elim
    have hu : ∀ x ∈ xs, x ≤ b := by
      intro x hx
      by_cases hb : x ≤ b
      · exact hb
      · exact False.elim (he ⟨x,hx,by omega⟩)
    have hs := support_upper xs b hu
    omega

-- A valid witness maps to one member of a bounded invariant list. The
-- corresponding mask recovers the actual common secret.
theorem any_witness_recovers {W U Z Y I : Type}
    (valid : W → Prop) (inv : W → U) (u : I → U) (pad : I → U → Z)
    (cipher : I → Z) (decode : Z → Z → Z)
    (z : Z) (f : Z → Y) (y : Y) (hy : f z = y)
    (cover : ∀ w, valid w → ∃ i, inv w = u i)
    (correct : ∀ i, decode (cipher i) (pad i (u i)) = z) :
    ∀ w, valid w → ∃ i, f (decode (cipher i) (pad i (inv w))) = y := by
  intro w hw
  obtain ⟨i,hi⟩ := cover w hw
  exact ⟨i,by rw [hi,correct,hy]⟩

theorem negative_transfer {W Z Y : Type}
    (V : W → Prop) (f : Z → Y) (y : Y)
    (toAnchor : ∀ w, V w → ∃ z, f z = y)
    (neg : ¬ ∃ z, f z = y) : ¬ ∃ w, V w := by
  rintro ⟨w,hw⟩
  exact neg (toAnchor w hw)

#print axioms mask_bit
#print axioms pivot_bit
#print axioms sign_xor
#print axioms support_upper
#print axioms support_pigeonhole
#print axioms any_witness_recovers
#print axioms negative_transfer
end Cycle1191
