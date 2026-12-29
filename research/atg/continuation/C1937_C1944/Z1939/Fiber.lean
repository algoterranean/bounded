import Std
namespace Z1939

/-- A genuine local Boolean fiber with unique output determines that bit
    from its actual predictor tuple, irrespective of arithmetic place. -/
theorem functional_force {W A : Type} (read : W → A) (out : W → Bool)
    (f : A → Bool) (Valid : W → Prop)
    (identity : ∀ w, Valid w → out w = f (read w))
    (x y : W) (hx : Valid x) (hy : Valid y) (h : read x = read y) :
    out x = out y := by rw [identity x hx,identity y hy,h]

def Agree (S : Nat → Prop) (x y : Nat → Bool) :=
  ∀ i, S i → x i = y i

/-- A verified functional or affine closure step adds no advice bit. -/
theorem closure_union (S T : Nat → Prop) (x y : Nat → Bool)
    (hs : Agree S x y) (ht : Agree T x y) :
    Agree (fun i => S i ∨ T i) x y := by
  intro i hi
  cases hi with
  | inl h => exact hs i h
  | inr h => exact ht i h

/-- If a genuine canonical trace is deterministic in its exogenous
    fields, equal exogenous values imply equal complete witness. -/
theorem deterministic_trace {W A : Type} (read : W → A)
    (lift : A → W) (Val : W → Prop)
    (codec : ∀ w, Val w → lift (read w) = w)
    (u v : W) (hu : Val u) (hv : Val v) (e : read u = read v) :
    u = v := by rw [← codec u hu,← codec v hv,e]

/-- On actual input fields the deterministic trace lift itself supplies
    a genuine decoded candidate, with no advice for auxiliary gates. -/
theorem actual_trace_candidate {W A : Type} (read : W → A)
    (lift : A → W) (Val : W → Prop)
    (codec : ∀ w, Val w → lift (read w) = w)
    (w : W) (hw : Val w) : ∃ a, Val (lift a) := by
  exact ⟨read w,by rw [codec w hw]; exact hw⟩

/-- When all original bit positions are in verified closure, an arbitrary
    candidate that agrees on them is exactly the actual bit word. -/
theorem whole_word (S : Nat → Prop) (x y : Nat → Bool)
    (all : ∀ i, S i) (h : Agree S x y) : x = y := by
  funext i; exact h i (all i)

#print axioms functional_force
#print axioms closure_union
#print axioms deterministic_trace
#print axioms actual_trace_candidate
#print axioms whole_word
end Z1939
