import PaperII

namespace R1316
open ATG.PaperII

def strokeCost (ls : List Literal) : Nat :=
  (ls.map (fun l => l.zeroBasedName+1)).sum

theorem literal_stream_length (ls : List Literal) :
    (ls.map encodeLiteral).flatten.length = 3 * strokeCost ls + 6 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, RawParser.literal_length,
      ih, strokeCost, List.sum_cons, List.length_cons]
    omega

theorem clause_length (ls : List Literal) :
    (encodeClause ls).length = 3 * strokeCost ls + 6 * ls.length + 6 := by
  simp only [encodeClause, List.length_append, literal_stream_length]
  simp [tokenOpen, tokenClose]; omega

theorem formula_stroke_bound (f : CNF) :
    3 * strokeCost f.flatten ≤ (encodeCNF f).length := by
  induction f with
  | nil => decide
  | cons c f ih =>
    simp only [encodeCNF, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at *
    have hcost : strokeCost (c ++ f.flatten) = strokeCost c + strokeCost f.flatten := by
      simp [strokeCost]
    rw [hcost, clause_length]
    omega

theorem triangular_stroke_sum (xs : List Nat) (m : Nat)
    (hmin : ∀ a ∈ xs, m ≤ a)
    (hstrict : xs.Pairwise (· < ·)) :
    xs.length * (xs.length + 1) + 2 * m * xs.length ≤
      2 * (xs.map (fun j => j+1)).sum := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have ha : m ≤ a := hmin a (by simp)
    rw [List.pairwise_cons] at hstrict
    have htail : ∀ b ∈ xs, a+1 ≤ b := by
      intro b hb
      exact hstrict.1 b hb
    have h := ih (a+1) htail hstrict.2
    have hp : m * xs.length ≤ a * xs.length := Nat.mul_le_mul_right xs.length ha
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at *
    omega

theorem triangular_stroke_sum_zero (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    xs.length * (xs.length + 1) ≤ 2 * (xs.map (fun j => j+1)).sum := by
  simpa using triangular_stroke_sum xs 0 (fun _ _ => Nat.zero_le _) h

theorem sublist_sum_bound {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.sum_cons]; omega
  | cons₂ a h ih => simp only [List.sum_cons]; omega

theorem selected_distinct_variable_bound
    (f : CNF) (xs ys : List Nat)
    (hordered : xs.Pairwise (· < ·))
    (hperm : xs.Perm ys)
    (hselected : ys.Sublist (f.flatten.map Literal.zeroBasedName)) :
    3 * (xs.length * (xs.length+1)) ≤ 2 * (encodeCNF f).length := by
  have htr := triangular_stroke_sum_zero xs hordered
  have hsum := (hperm.map (fun j => j+1)).sum_nat
  have hs := sublist_sum_bound (hselected.map (fun j => j+1))
  have hb := formula_stroke_bound f
  simp only [List.map_map, Function.comp_def] at hs
  change (ys.map (fun j => j+1)).sum ≤ strokeCost f.flatten at hs
  omega

#print axioms sublist_sum_bound
#print axioms selected_distinct_variable_bound
#print axioms literal_stream_length
#print axioms clause_length
#print axioms formula_stroke_bound
#print axioms triangular_stroke_sum
#print axioms triangular_stroke_sum_zero

end R1316
