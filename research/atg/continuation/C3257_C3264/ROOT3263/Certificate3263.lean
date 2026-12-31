import Std
namespace ROOT3263
inductive Answer (W E : Type) where
  | yes : W → Answer W E
  | no : E → Answer W E

def tag {W E : Type} : Answer W E → Bool
  | .yes _ => true
  | .no _ => false

def Valid {X W E : Type} (CP : X → W → Prop) (ER : X → E → Prop)
    (x:X) : Answer W E → Prop
  | .yes w => CP x w
  | .no p => ER x p

/-- The sign of an actual signed-certificate selector decides membership,
using only the genuine two certificate soundness directions. -/
theorem selectorDecides {X W E : Type} (Sat : X → Prop)
    (CP : X → W → Prop) (ER : X → E → Prop)
    (pos : ∀ x w, CP x w → Sat x)
    (neg : ∀ x e, ER x e → ¬ Sat x)
    (f : X → Answer W E) (ok : ∀ x, Valid CP ER x (f x)) :
    ∀ x, tag (f x) = true ↔ Sat x := by
  intro x
  have h := ok x
  cases hf : f x with
  | yes w =>
    rw [hf] at h
    exact ⟨fun _ => pos x w h, fun _ => rfl⟩
  | no e =>
    rw [hf] at h
    have hn := neg x e h
    constructor
    · intro ht
      cases ht
    · intro hs
      exact False.elim (hn hs)

/-- Pull a genuine signed geometric answer back to the source.
The theorem requires both actual lift/projection and proof-refutation map. -/
theorem signedPullback {X Y W U E V : Type}
    (SatW : X → W → Prop) (Ref : X → E → Prop)
    (CP : Y → U → Prop) (ER : Y → V → Prop)
    (enc : X → Y) (down : X → U → W) (proofDown : X → V → E)
    (hd : ∀ x u, CP (enc x) u → SatW x (down x u))
    (hp : ∀ x p, ER (enc x) p → Ref x (proofDown x p))
    {x : X} {ans : Answer U V} (h : Valid CP ER (enc x) ans) :
    ∃ a : Answer W E, Valid SatW Ref x a := by
  cases ans with
  | yes w => exact ⟨.yes (down x w), hd x w h⟩
  | no p => exact ⟨.no (proofDown x p), hp x p h⟩

/-- A length-bounded cut containing a negative instance but no short proofs
omits both signs; no completeness inference from one certificate family. -/
theorem cutFailure {X W E : Type} (CP : X → W → Prop)
    (ER : X → E → Prop) (lw : W → Nat) (le : E → Nat)
    (x : X) (n : Nat) (negative : ∀ w, ¬ CP x w)
    (noShort : ∀ e, le e ≤ n → ¬ ER x e) :
    ¬ ∃ ans : Answer W E, (match ans with
      | .yes w => lw w ≤ n | .no e => le e ≤ n) ∧ Valid CP ER x ans := by
  rintro ⟨a, hlen, hval⟩
  cases a with
  | yes w => exact negative w hval
  | no e => exact noShort e hlen hval

/-- Transfer of an exterior polynomial negative proof bound, using actual
witness/refutation pullback sizes. -/
theorem proofBound {X Y E V : Type} (Ref : X → E → Prop)
    (ER : Y → V → Prop) (enc : X → Y) (pdown : X → V → E)
    (lx : X → Nat) (ly : Y → Nat) (le : E → Nat) (lv : V → Nat)
    (a b c : Nat)
    (hsize : ∀ x, ly (enc x)+2≤(lx x+2)^a)
    (hdown : ∀ x v, ER (enc x) v → Ref x (pdown x v))
    (hproof : ∀ x v, le (pdown x v)≤(lx x+lv v+2)^c)
    (x : X) (v : V) (hv : ER (enc x) v) (hb : lv v≤(ly (enc x)+2)^b) :
    ∃ e, Ref x e ∧ le e≤(lx x+(lx x+2)^(a*b)+2)^c := by
  have hvb : lv v ≤ (lx x+2)^(a*b) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans hb (Nat.pow_le_pow_left (hsize x) b)
  refine ⟨pdown x v, hdown x v hv, Nat.le_trans (hproof x v) ?_⟩
  exact Nat.pow_le_pow_left (by omega) c

#print axioms selectorDecides
#print axioms signedPullback
#print axioms cutFailure
#print axioms proofBound
end ROOT3263
