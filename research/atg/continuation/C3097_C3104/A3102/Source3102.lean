import Affine3102
import Fallback3094
namespace A3102
open ATG.PaperII

def wrappedMenu (width off : Nat) (basis : List Nat) (pref : Word) : List Word :=
  (affineWords width off basis).map (fun w=>pref++w++[true])

theorem wrapped_menu_length (width off : Nat) (basis : List Nat) (pref : Word) :
    (wrappedMenu width off basis pref).length=2^basis.length := by
  simp [wrappedMenu,affine_words_length]

/-- Actual literal raw checker, with certified full fallback schedule.
    Each actual fallback history may have any finite number of updates.
    The generator computes only a small common affine output envelope;
    no hidden selector word or bounded history length necessary. -/
theorem affine_source_count (g : Nat→Word) (h : Nat→Nat→Word)
    (S : Nat→Prop) (B : Nat) (hinf : InfiniteOn S)
    (width off : Nat→Nat) (basis : Nat→List Nat) (pref : Nat→Word)
    (actualMode : ∀ j m,S m→RawParser.verify (g m) (h j m)=true →
      (∃ (start : Nat) (updates : List (Nat→Nat)),
        InCoset (off m) (basis m) start ∧
        (∀ f ∈ updates,∀ x,InCoset (off m) (basis m) x→
          InCoset (off m) (basis m) (f x)) ∧
        h j m = pref m ++ wordOfMask (width m)
          (updates.foldl (fun x f=>f x) start) ++ [true]) ∨ m≤B) :
    let menu := fun m=>wrappedMenu (width m) (off m) (basis m) (pref m)
    InfiniteOn (fun m=>S m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
     CountModulus RawParser.verify h g
       (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
       (fun _=>some (B+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ S B hinf
  intro j m hs hv
  rcases actualMode j m hs hv with ⟨start,updates,hstart,hstep,he⟩|hle
  · left
    rw [he]
    apply List.mem_map.mpr
    exact ⟨_,affine_words_cover _ _ _ (schedule_invariant _ _ _ _ hstart hstep),rfl⟩
  · exact Or.inr hle

#print axioms wrapped_menu_length
#print axioms affine_source_count
end A3102
