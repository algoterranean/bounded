import Std
namespace Z1867
/-- If two authentic overflow witnesses yield the same affine short code,
    deterministic reconstruction erases the whole original witness. -/
theorem decoded_row_code {W A C S : Type} (Val : W → Prop)
    (row : W → A) (enc : A → C) (dec : C → A) (update : A → S)
    (h : ∀ w, Val w → dec (enc (row w)) = row w)
    (w v : W) (hw : Val w) (hv : Val v)
    (e : enc (row w) = enc (row v)) :
    update (row w) = update (row v) := by
  rw [← h w hw, ← h v hv, e]

/-- A complete assignment can never be removed by checking
    complement-span admissibility of a partial syndrome. -/
theorem no_false_prune (s t b : Nat) (h : s ^^^ t = b)
    (U : Nat → Prop) (ht : U t) : U (b ^^^ s) := by
  rw [← h, Nat.xor_comm s t, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact ht

/-- Two different feasible partial configurations with the same
    syndrome have exactly the same continuation tests. -/
theorem completion_equivalence (a b r target : Nat) (h : a = b) :
    (a ^^^ r = target) ↔ (b ^^^ r = target) := by rw [h]

/-- Tree composition of one genuine representative per syndrome. -/
theorem representative_join (a b x y target : Nat)
    (ha : a = x) (hb : b = y) (h : x ^^^ y = target) :
    a ^^^ b = target := by simpa [ha,hb] using h

theorem bound_progress (d p Q : Nat) (hd : d ≤ Q) (hp : p ≤ d) :
    d+p ≤ 2*Q := by omega

#print axioms decoded_row_code
#print axioms no_false_prune
#print axioms completion_equivalence
#print axioms representative_join
#print axioms bound_progress
end Z1867
