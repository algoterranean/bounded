import Std
namespace G3276

theorem blocked_threshold (m ℓ : Nat) (Pass : Prop)
    (lift : m < ℓ → Pass) (blocked : ¬Pass) : ℓ ≤ m := by
  exact Nat.le_of_not_gt (fun h => blocked (lift h))

theorem slack_min_upper (m ℓ d : Nat)
    (base : ℓ ≤ m) (least : d ≤ m - ℓ) (guess : m ≤ ℓ + d) :
    m = ℓ + d := by omega

theorem exact_uncovered {B : Type} (R : B → Prop) [DecidablePred R]
    (L P U : List B) (ℓ d : Nat)
    (split : L = P ++ U)
    (pos : ∀ b ∈ P, R b)
    (size : U.length = ℓ+d)
    (least : ℓ+d ≤ (L.filter fun b => !decide (R b)).length) :
    ∀ b ∈ U, ¬R b := by
  have hp : P.filter (fun b => !decide (R b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [pos a ha]
  have hc : U.length ≤ (U.filter fun b => !decide (R b)).length := by
    simpa [split,List.filter_append,hp,size] using least
  intro b hb
  have h := (List.length_filter_eq_length_iff.mp
    (Nat.le_antisymm (List.length_filter_le _ _) hc)) b hb
  simpa using h

def countTrue (L : List Bool) := (L.filter id).length

theorem countTrue_cons (x : Bool) (L : List Bool) :
    countTrue (x::L) = (if x then 1 else 0)+countTrue L := by
  cases x <;> simp [countTrue] <;> omega

def atleast : Nat → List Bool → Bool
  | 0, _ => true
  | _+1, [] => false
  | t+1, x::L => atleast (t+1) L || (x && atleast t L)

theorem atleast_exact (L : List Bool) (t : Nat) :
    atleast t L=true ↔ t≤countTrue L := by
  induction L generalizing t with
  | nil => cases t <;> simp [atleast,countTrue]
  | cons x L ih =>
    cases t with
    | zero => simp [atleast]
    | succ t =>
      cases x with
      | false => simp [atleast,countTrue_cons,ih]
      | true =>
        simp [atleast,countTrue_cons,ih]
        omega

#print axioms blocked_threshold
#print axioms slack_min_upper
#print axioms exact_uncovered
#print axioms countTrue_cons
#print axioms atleast_exact
end G3276
