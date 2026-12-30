import Std
set_option autoImplicit false
namespace Cycle1171

-- Actual rectangle includes a final marker, and at least d+1 rows.
theorem clock_length_dominates (d t n : Nat)
    (hn : n = (d+1)*(t+1)+1) : d ≤ n := by
  rw [hn]
  have h : d+1 ≤ (d+1)*(t+1) := by
    calc
      d+1 = (d+1)*1 := by simp
      _ ≤ (d+1)*(t+1) := Nat.mul_le_mul_left _ (by omega)
  omega

def lengthWord (w : List Bool) (d : Nat) : List Bool :=
  List.replicate (min w.length d) true

theorem lengthWord_correct (w : List Bool) (d : Nat) (hd : d ≤ w.length) :
    (lengthWord w d).length = d := by
  simp [lengthWord,Nat.min_eq_right hd]

-- Abstract prenex equivalence when a marked anchor response has
-- an actual witness at least as long as the numerical degree.
theorem magnitude_equiv {A F Y : Type} (Q : A → Nat → F → Y → Prop)
    (anchor : F) (rect : Y → List Bool)
    (bound : ∀ a d y, Q a d anchor y → d ≤ (rect y).length) :
    (∃ (a : A) (u : List Bool), ∀ f, ∃ y, Q a u.length f y) ↔
    (∃ (a : A) (d : Nat), ∀ f, ∃ y, Q a d f y) := by
  constructor
  · rintro ⟨a,u,h⟩
    exact ⟨a,u.length,h⟩
  · rintro ⟨a,d,h⟩
    obtain ⟨y,hy⟩ := h anchor
    let u := lengthWord (rect y) d
    refine ⟨a,u,?_⟩
    intro f
    have hd : u.length = d := lengthWord_correct _ _ (bound a d y hy)
    rw [hd]
    exact h f

-- A valid first-round answer is semantic, so no later witness can reverse it.
theorem truthful_no_survives {F W : Type} (valid : F → W → Prop)
    (f : F) (h : ¬ ∃ w, valid f w) (w : W) :
    ¬ valid f w := fun hv => h ⟨w,hv⟩

-- For a fresh key in any batch, choosing YES exactly on the
-- supplied verified pair covers every query in that batch.
def localYes {F W : Type} (valid : F → W → Prop)
    (pairs : List (F × W)) (f : F) : Prop :=
  ∃ w, (f,w) ∈ pairs ∧ valid f w

theorem fresh_local_no {F W : Type} (valid : F → W → Prop)
    (pairs : List (F × W)) (f : F) (w : W)
    (hm : (f,w) ∈ pairs) (h : ¬ localYes valid pairs f) :
    ¬ valid f w := fun hv => h ⟨w,hm,hv⟩

theorem two_batches_covered {F W : Type} (valid : F → W → Prop)
    (firstKeys : List F) (second : List (F × W))
    (verdict : F → Prop)
    (truthful : ∀ f, f ∈ firstKeys → (verdict f ↔ ∃ w, valid f w))
    (fresh : ∀ f, f ∉ firstKeys → (verdict f ↔ localYes valid second f))
    (f : F) (w : W) (hm : (f,w) ∈ second) :
    (verdict f → ∃ a, valid f a) ∧ (¬ verdict f → ¬ valid f w) := by
  classical
  by_cases h : f ∈ firstKeys
  · constructor
    · exact (truthful f h).mp
    · intro hn hv
      exact hn ((truthful f h).mpr ⟨w,hv⟩)
  · constructor
    · intro hy
      obtain ⟨a,_,ha⟩ := (fresh f h).mp hy
      exact ⟨a,ha⟩
    · intro hn hv
      exact hn ((fresh f h).mpr ⟨w,hm,hv⟩)

-- An ordinary inclusive clock dominates 2^d, even for tiny formula length.
theorem clock_floor (n d : Nat) : 2^d ≤ (n+2)^d :=
  Nat.pow_le_pow_left (by omega) d

#print axioms clock_length_dominates
#print axioms lengthWord_correct
#print axioms magnitude_equiv
#print axioms truthful_no_survives
#print axioms fresh_local_no
#print axioms two_batches_covered
#print axioms clock_floor
end Cycle1171
