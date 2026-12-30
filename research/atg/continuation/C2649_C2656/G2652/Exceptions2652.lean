import Reuse2652
import Width2644
namespace ATG.G2652
variable {F Z : Type} [DecidableEq F]
def patched (W : F→Z→Bool) (tree : F→QueryTree Z) (k : Nat)
    (bad : List F) (f : F) : Bool :=
  querySolve (W f) (tree f) k || bad.contains f
theorem patched_correct (W : F→Z→Bool) (tree : F→QueryTree Z) (k : Nat)
    (bad : List F) (f : F)
    (sound : ∀ f∈bad,∃ z,W f z=true)
    (cover : (∃ z,W f z=true)→querySolve (W f) (tree f) k=true ∨ f∈bad) :
    patched W tree k bad f=true ↔ ∃ z,W f z=true := by
  rw [patched,Bool.or_eq_true]
  constructor
  · intro h
    rcases h with h|h
    · exact querySolve_sound _ _ _ h
    · exact sound f (List.contains_iff_mem.mp h)
  · intro h
    rcases cover h with h|h
    · exact Or.inl h
    · exact Or.inr (List.contains_iff_mem.mpr h)
#print axioms patched_correct
end ATG.G2652
