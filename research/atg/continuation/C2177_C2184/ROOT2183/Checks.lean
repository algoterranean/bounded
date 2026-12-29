import Std
namespace ROOT2183
-- The positive wrapper has a known 1-branch and a 0-branch iff G is SAT.
theorem forced_left {X : Type} (G : X → Prop) :
 (∃ x, G x) ↔ (∃ b : Bool, ∃ x, b = false ∧ (b = true ∨ G x)) := by
 constructor
 · intro ⟨x,h⟩
   exact ⟨false,x,rfl,Or.inr h⟩
 · intro ⟨b,x,hb,h⟩
   cases b
   · exact ⟨x, h.resolve_left (by decide)⟩
   · cases hb
theorem positive_wrapper {X : Type} (G : X → Prop) (x : X) :
 ∃ b, b = true ∨ G x := ⟨true,Or.inl rfl⟩
-- Only the first preferred child of an always-positive wrapper is needed.
theorem local_complete_iff_global {F : Type} (sat : F → Prop) (c : F → Bool)
 (left : F → F) (lift : ∀ f, sat (left f) ↔ sat f)
 (safe : ∀ f, c f = true → ¬ sat f) :
 (∀ f, ¬ sat (left f) → c (left f) = true) ↔
 (∀ f, c (left f) = true ↔ ¬ sat f) := by
 constructor
 · intro h f
   constructor
   · intro hc hs
     exact safe (left f) hc ((lift f).mpr hs)
   · intro hn
     apply h f
     intro hs
     exact hn ((lift f).mp hs)
 · intro h f hn
   exact (h f).mpr (fun hs => hn ((lift f).mpr hs))
-- Once decisions are exact, every chosen child preserves positivity.
theorem choose_child_safe {S : Type} (sat : S → Prop) (z o : S → S)
 (c : S → Bool) (split : ∀ s, sat s ↔ sat (z s) ∨ sat (o s))
 (exactNeg : ∀ s, c s = true ↔ ¬ sat s)
 (s : S) (hs : sat s) : sat (if c (z s) then o s else z s) := by
 cases h : c (z s)
 · simp [h]
   classical
   by_cases hz : sat (z s)
   · exact hz
   · have hh := (exactNeg (z s)).mpr hz
     simp [h] at hh
 · simp [h]
   exact ((split s).mp hs).resolve_left ((exactNeg (z s)).mp h)
-- Explicit finite trace: no semantic search over all candidate prefixes.
theorem trace_preserves (a : Nat → Bool) (n : Nat) (h0 : a 0 = true)
 (hs : ∀ i < n, a i = true → a (i+1) = true) : a n = true := by
 induction n with
 | zero => exact h0
 | succ k ih =>
   exact hs k (Nat.lt_succ_self k) (ih fun i hi => hs i (Nat.lt_trans hi (Nat.lt_succ_self k)))
-- An accepted proof on a false preferred branch preserves the least path.
theorem first_difference_refutes (cert : Bool) (satisfiesZero : Prop)
 (hcert : cert = true) (safe : cert = true → ¬ satisfiesZero)
 (hz : satisfiesZero) : False := safe hcert hz
#print axioms forced_left
#print axioms positive_wrapper
#print axioms local_complete_iff_global
#print axioms choose_child_safe
#print axioms trace_preserves
#print axioms first_difference_refutes
end ROOT2183
