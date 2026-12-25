import Std
namespace TrackA.Total

inductive Tree where
  | leaf : Bool → Tree
  | ask : Nat → Tree → Tree → Tree

def run (x : Nat → Bool) : Tree → Bool
  | .leaf b => b
  | .ask i l r => run x (if x i then r else l)
termination_by t => sizeOf t
decreasing_by split <;> simp <;> omega

def path (x : Nat → Bool) : Tree → List Nat
  | .leaf _ => []
  | .ask i l r => i :: path x (if x i then r else l)
termination_by t => sizeOf t
decreasing_by split <;> simp <;> omega

theorem path_determines (x y : Nat → Bool) (t : Tree)
    (h : ∀ i ∈ path x t, y i = x i) : run y t = run x t := by
  induction t with
  | leaf b => simp [run]
  | ask i l r hl hr =>
    have same := h i (by simp [path])
    simp only [run, same]
    cases hi : x i
    · apply hl
      intro j hj
      exact h j (by simp [path, hi, hj])
    · apply hr
      intro j hj
      exact h j (by simp [path, hi, hj])

def patch (base edited : Nat → Bool) (xs : List Nat) : Nat → Bool :=
  fun i => if i ∈ xs then edited i else base i

-- A marked-neighborhood check guarantees that no short list of
-- permitted single-coordinate changes can alter the output.
theorem local_check (base edited : Nat → Bool) (t : Tree) (k : Nat)
    (allowed : Nat → Prop)
    (step : ∀ xs : List Nat, xs.length < k → ∀ i, allowed i →
      run (patch base edited (i::xs)) t = run (patch base edited xs) t)
    (xs : List Nat) (ok : ∀ i ∈ xs, allowed i) (h : xs.length ≤ k) :
    run (patch base edited xs) t = run base t := by
  induction xs with
  | nil =>
    have hp : patch base edited [] = base := by funext i; simp [patch]
    rw [hp]
  | cons i xs ih =>
    rw [step xs (by simp at h; omega) i (ok i (by simp))]
    exact ih (fun j hj => ok j (by simp [hj])) (by simp at h; omega)

theorem few_path_hits (base edited : Nat → Bool) (t : Tree) (k : Nat)
    (allowed : Nat → Prop)
    (edits : ∀ i, edited i ≠ base i → allowed i)
    (step : ∀ xs : List Nat, xs.length < k → ∀ i, allowed i →
      run (patch base edited (i::xs)) t = run (patch base edited xs) t)
    (few : ((path edited t).filter (fun i => edited i != base i)).length ≤ k) :
    run edited t = run base t := by
  let xs := (path edited t).filter (fun i => edited i != base i)
  have ok : ∀ i ∈ xs, allowed i := by
    intro i hi
    apply edits
    simpa using (List.mem_filter.mp hi).2
  have agrees : ∀ i ∈ path edited t, patch base edited xs i = edited i := by
    intro i hi
    by_cases he : edited i = base i
    · simp [patch,he]
    · have mem : i ∈ xs := List.mem_filter.mpr ⟨hi, by simpa using he⟩
      simp [patch,mem]
  exact (path_determines _ _ _ agrees).symm.trans (local_check _ _ _ _ _ step xs ok few)

-- A rejected key is replaced only if a terminal witness verifies
-- the corresponding key in the other version as well.
theorem promote {F B : Type} (good : F → B → Prop) (f g : F) (b : B)
    (lock : f = g) (cert : good f b) : good g b := by
  exact lock ▸ cert

#print axioms few_path_hits
#print axioms promote
end TrackA.Total
