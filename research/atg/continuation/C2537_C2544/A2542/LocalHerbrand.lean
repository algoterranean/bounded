import Lean
namespace ATG.LocalHerbrand2542

/-- Elementary polynomial-in-the-log budget composition: one outer
query sequence of length at most B^a, each paid at B^b. -/
theorem local_cost_compose (B a b k t : Nat)
    (hk : k≤B^a) (ht : t≤B^b) :
    k*t≤B^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hk ht

/-- Literal compact data followed by regular padding stays readable
without iterating through the padded length. -/
def paddedBit (data : List Bool) (i : Nat) : Bool := data[i]?.getD false

theorem paddedBit_tail (data : List Bool) (i : Nat) (hi : data.length≤i) :
    paddedBit data i=false := by
  simp [paddedBit,List.getElem?_eq_none_iff.mpr hi]

theorem paddedBit_prefix (data : List Bool) (i : Nat) (hi : i<data.length) :
    paddedBit data i=data[i] := by
  simp [paddedBit,List.getElem?_eq_getElem hi]

/-- Fresh Skolem replies are memoized by actual input word equality
so repeated equal terms denote the same response. -/
def memo {Y Z : Type} [DecidableEq Y] (L : List (Y×Z)) (y : Y) : Option Z :=
  match L with
  | [] => none
  | (a,z)::xs => if y=a then some z else memo xs y

theorem memo_preserve {Y Z : Type} [DecidableEq Y]
    (L : List (Y×Z)) (a y : Y) (z w : Z)
    (h : memo L y=some w) (hn : memo L a=none) :
    memo ((a,z)::L) y=some w := by
  have hne : y≠a := by
    intro he
    subst a
    rw [h] at hn
    contradiction
  simp [memo,hne,h]

theorem memo_new {Y Z : Type} [DecidableEq Y]
    (L : List (Y×Z)) (a : Y) (z : Z) :
    memo ((a,z)::L) a=some z := by simp [memo]

theorem memo_sound {Y Z : Type} [DecidableEq Y] (Hit : Y→Z→Prop)
    (L : List (Y×Z)) (valid : ∀ a∈L,Hit a.1 a.2)
    (a : Y) (z : Z) (h : memo L a=some z) :
    Hit a z := by
  induction L with
  | nil => simp [memo] at h
  | cons p xs ih =>
    cases p with
    | mk b w =>
      by_cases he : a=b
      · subst b
        simp [memo] at h
        subst w
        exact valid (a,z) (by simp)
      · have vv : ∀ p∈xs, Hit p.1 p.2 := by
          intro p hp
          exact valid p (List.mem_cons_of_mem _ hp)
        exact ih vv (by simpa [memo,he] using h)

/-- A complete actual counterexample list defeats the finite
disjunction produced by a Herbrand/KPT extraction. -/
theorem finite_negated_matrix {Y Z : Type} (legal : Y→Prop)
    (hit : Y→Z→Prop) (ys : List Y) (reply : Y→Z)
    (h : ∀ y∈ys,legal y → hit y (reply y)) :
    ∀ y∈ys,¬ (legal y ∧ ¬ hit y (reply y)) := by
  intro y hy hh
  exact hh.2 (h y hy hh.1)

#print axioms local_cost_compose
#print axioms paddedBit_tail
#print axioms paddedBit_prefix
#print axioms memo_preserve
#print axioms memo_new
#print axioms memo_sound
#print axioms finite_negated_matrix
end ATG.LocalHerbrand2542
