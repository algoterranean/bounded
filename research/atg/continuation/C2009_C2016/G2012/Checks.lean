import Std
namespace G2012
def packFrame (a : List Bool) : List Bool := List.replicate a.length true ++ [false] ++ a
def lenRead : List Bool → Option (Nat × List Bool)
 | [] => none
 | false::r => some (0,r)
 | true::r => (lenRead r).map (fun (n,r) => (n+1,r))
def first (s : List Bool) : Option (List Bool × List Bool) :=
 match lenRead s with
 | none => none
 | some (n,r) => if n ≤ r.length then some (r.take n,r.drop n) else none
theorem lenRead_head (n : Nat) (r : List Bool) :
 lenRead (List.replicate n true ++ false::r) = some (n,r) := by
 induction n with
 | zero => rfl
 | succ n ih => simp [List.replicate_succ,lenRead,ih]
theorem frame_roundtrip (a b : List Bool) : first (packFrame a ++ b) = some (a,b) := by
 unfold first packFrame
 simp only [List.append_assoc,List.singleton_append]
 rw [List.cons_append,lenRead_head]
 simp
theorem frame_injective (a b x y : List Bool) :
 packFrame a ++ x = packFrame b ++ y → a=b ∧ x=y := by
 intro h
 have hh := congrArg first h
 rw [frame_roundtrip,frame_roundtrip] at hh
 exact Prod.mk.inj (Option.some.inj hh)
def Q (static marked yes no val : Prop) := static ∧ (¬marked ∨ yes ∨ (no ∧ ¬val))
theorem no_challenge (S M Y N V : Prop) (hs:S) (hm:M) (hy:¬Y) (hn:N) :
 Q S M Y N V ↔ ¬V := by
 constructor
 · intro h
   rcases h.2 with h | h | h
   · exact False.elim (h hm)
   · exact False.elim (hy h)
   · exact h.2
 · intro h
   exact ⟨hs,Or.inr (Or.inr ⟨hn,h⟩)⟩
theorem yes_independent (S M Y N V : Prop) (hs:S) (hy:Y) : Q S M Y N V :=
 ⟨hs,Or.inr (Or.inl hy)⟩
theorem malformed_guard (S M Y N V : Prop) (hs:S) (hm:¬M) : Q S M Y N V :=
 ⟨hs,Or.inl hm⟩
theorem lift_no {W Z : Type} (oldVal : W → Prop) (newVal : Z → Prop) (f : W → Z)
 (forward : ∀ w, oldVal w → newVal (f w)) (w : W) (h : ¬ newVal (f w)) :
 ¬ oldVal w := fun v => h (forward w v)
theorem lift_yes {W Z : Type} (oldVal : W → Prop) (newVal : Z → Prop) (g : Z → W)
 (backward : ∀ z, newVal z → oldVal (g z)) (z : Z) (h : newVal z) :
 oldVal (g z) := backward z h
#print axioms lenRead_head
#print axioms frame_roundtrip
#print axioms frame_injective
#print axioms no_challenge
#print axioms yes_independent
#print axioms malformed_guard
#print axioms lift_no
#print axioms lift_yes
end G2012
