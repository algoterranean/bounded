import Std
namespace R2977

def Factor (n d : Nat) : Prop := 1 < d ∧ d < n ∧ d ∣ n

-- Visible atoms are either ordinary indivisible atoms, or the one
-- unresolved product.  A repeated atom is permitted.
def prod : List Nat → Nat
  | [] => 1
  | a :: L => a * prod L

def candidate : List Nat → Option Nat
  | a :: _ :: _ => some a
  | _ => none

theorem visible_sound (a b : Nat) (L : List Nat)
    (ha : 1 < a) (hb : 1 < b) (hL : 0 < prod L) :
    Factor (prod (a :: b :: L)) a := by
  simp only [prod]
  refine ⟨ha, ?_, ⟨b * prod L, rfl⟩⟩
  have h : 1 < b * prod L := by
    have : b ≤ b * prod L := Nat.le_mul_of_pos_right b hL
    omega
  have hp := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < a)
  simpa using hp

theorem no_visible_factor (h : Nat) (atoms : List Nat)
    (single : ∀ x ∈ atoms, x ≠ h → ∀ d, ¬Factor x d)
    (none : candidate atoms = Option.none)
    {d : Nat} (hf : Factor (prod atoms) d) :
    prod atoms = h ∧ Factor h d := by
  cases atoms with
  | nil => simp [Factor,prod] at hf; omega
  | cons a xs =>
    cases xs with
    | nil =>
      have he : a = h := by
        by_cases hn : a = h
        · exact hn
        · exact False.elim (single a (by simp) hn d (by simpa [prod] using hf))
      subst a
      simp_all [prod]
    | cons b xs => simp [candidate] at none

-- Literal positive/negative reply signs; the actual physical-history
-- component is kept independent of this finite sign/witness lemma.
def ReplyOK {W : Type} (V : W → Prop) (yes : Bool) (challenge : W) : Prop :=
    if yes then ∃ a,V a else ¬ V challenge

theorem failed_no_extract {W : Type} (V : W → Prop) (challenge : W)
    {h : Nat} {decode : W→Nat}
    (projection : V challenge → Factor h (decode challenge))
    (fail : ¬ ReplyOK V false challenge) :
    Factor h (decode challenge) := by
  classical
  apply projection
  simpa [ReplyOK] using fail

theorem supplied_yes_pass {W : Type} (V : W → Prop) (w a : W)
    (h : V a) : ReplyOK V true w := by
  exact ⟨a,h⟩

theorem bad_reply_extract {W : Type} (V : W→Prop)
    (sign : Bool) (w : W) (h : Nat) (decode : W→Nat)
    (goodYes : sign=true→∃a,V a)
    (badNo : sign=false→V w→Factor h (decode w))
    (fail : ¬ReplyOK V sign w) :
    Factor h (decode w) := by
  cases sign with
  | false =>
    classical
    exact badNo rfl (by simpa [ReplyOK] using fail)
  | true => exact False.elim (fail (goodYes rfl))
#print axioms visible_sound
#print axioms no_visible_factor
#print axioms failed_no_extract
#print axioms supplied_yes_pass
#print axioms bad_reply_extract
end R2977
