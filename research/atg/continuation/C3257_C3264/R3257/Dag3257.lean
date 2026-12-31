import Std
namespace ATG.Dag3257

def walk {S : Type} (next : S → Bool → S) (bit : S → Bool) : Nat → S → S
  | 0, s => s
  | n+1, s => walk next bit n (next s (bit s))

theorem same_path {S : Type} (next : S → Bool → S) (b c : S → Bool)
    (he : ∀ s, b s = c s) (n : Nat) (s : S) :
    walk next b n s = walk next c n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [walk, he s]
    exact ih _

theorem roster_positive {F W : Type} (sat : F → W → Prop)
    (marked : F → Prop)
    (exact_ : ∀ f, marked f ↔ ∃ w, sat f w)
    (f : F) (h : marked f) : ∃ w, sat f w :=
  (exact_ f).mp h

theorem roster_negative {F W : Type} (sat : F → W → Prop)
    (marked : F → Prop)
    (exact_ : ∀ f, marked f ↔ ∃ w, sat f w)
    (f : F) (h : ¬marked f) : ∀ w, ¬sat f w := by
  intro w hw
  exact h ((exact_ f).mpr ⟨w,hw⟩)

/-- An unqueried binary choice cannot be recovered from a fixed reply
vector if two possible total oracles agree there and their required
outputs differ. The external tree argument constructs such oracles. -/
theorem nonadaptive_collision {O I B R : Type}
    (q : I → Bool) (value : O → I → B) (decode : O → R)
    (out : O → R) (a b : O)
    (same : ∀ i, q i = true → value a i = value b i)
    (fact : ∀ x y, (∀ i, q i = true → value x i = value y i) →
      decode x = decode y)
    (ha : decode a = out a) (hb : decode b = out b) (diff : out a ≠ out b) :
    False := by
  exact diff (ha.symm.trans ((fact a b same).trans hb))

#print axioms same_path
#print axioms roster_positive
#print axioms roster_negative
#print axioms nonadaptive_collision
end ATG.Dag3257
