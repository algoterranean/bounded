import Std
namespace ATG.Support2916

-- Actual support transport composition: transformations may reset hidden
-- padding, need not be injective or preserve number of source witnesses.
def foldMoves {X : Type} : List (X→X) → X → X
 | [],x => x
 | g::gs,x => foldMoves gs (g x)

theorem transport {X Z : Type} (valid : X→Prop) (out : X→Z)
    (gs : List (X→X)) (h : ∀ g∈gs, ∀ x, valid x → valid (g x) ∧ out (g x)=out x)
    (x:X) (hx : valid x) : valid (foldMoves gs x) ∧ out (foldMoves gs x)=out x := by
  induction gs generalizing x with
  | nil => exact ⟨hx,rfl⟩
  | cons g gs ih =>
    obtain ⟨hv,he⟩ := h g (by simp) x hx
    have hh := ih (fun f hf => h f (by simp [hf])) (g x) hv
    exact ⟨hh.1, hh.2.trans he⟩

-- Projected witness menu covers every realization after quotient reduction.
theorem quotient_cover {X Z S : Type} (valid : X→Prop) (out : X→Z) (seed : X→S)
    (reduce : X→X) (reps : List S) (menu : S→Z)
    (hred : ∀ x, valid x → valid (reduce x) ∧ out (reduce x)=out x ∧ seed (reduce x)∈reps)
    (hmenu : ∀ x, valid x → seed x∈reps → menu (seed x)=out x)
    (x:X) (hx:valid x) : out x ∈ reps.map menu := by
  obtain ⟨h1,h2,h3⟩ := hred x hx
  apply List.mem_map.mpr
  exact ⟨seed (reduce x),h3,(hmenu (reduce x) h1 h3).trans h2⟩

-- Every support column selected from a genuine row has a literal identity
-- submatrix if the row has at most one supported projection.
theorem identity_minor {Seed Z : Type} (S : Seed→Z→Prop)
    (pick : Z→Seed) (good : Z→Prop)
    (hex : ∀ z, good z → S (pick z) z)
    (unique : ∀ s a b, S s a → S s b → a=b)
    (a b : Z) (ha : good a) :
    S (pick a) b ↔ a=b := by
  constructor
  · intro hb
    exact unique (pick a) a b (hex a ha) hb
  · intro e
    subst b
    exact hex a ha

-- Specific binary syndrome kernel pair flips used by actual Q fixture.
theorem kernel_flip (a b c : Bool) : ((!a) ^^ (!b) ^^ c) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem canonical_syndrome (a b c : Bool) :
    (((a ^^ b ^^ c) ^^ false) ^^ false) = (a ^^ b ^^ c) := by simp

#print axioms transport
#print axioms quotient_cover
#print axioms identity_minor
#print axioms kernel_flip
#print axioms canonical_syndrome
end ATG.Support2916
