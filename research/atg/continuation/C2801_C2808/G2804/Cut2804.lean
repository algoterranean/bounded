import Std
namespace ATG.Cut2804

/-- Exact arithmetic kernel of factorizing two sides after fixing
    crossing labels. Finite distributivity is valid in every field too. -/
theorem scale_sum (a : Nat) (xs : List Nat) :
    (xs.map fun x=>a*x).sum = a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

theorem pair_sum (xs ys : List Nat) :
    (xs.flatMap fun a=>ys.map fun b=>a*b).sum = xs.sum*ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,sum_append,List.sum_cons,scale_sum,ih,Nat.add_mul]

def labels : List Nat → List (List Nat)
  | []=>[[]]
  | d::ds=>(List.range d).flatMap fun x=>(labels ds).map fun xs=>x::xs

theorem flat_length {α β:Type} (xs:List α)(f:α→List β)(k:Nat)
    (h:∀a∈xs,(f a).length=k):
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [h a (by simp),ih (fun b hb=>h b (by simp [hb]))]
    simp [Nat.add_mul,Nat.add_comm]

def prod : List Nat → Nat
  | []=>1
  | d::ds=>d*prod ds

theorem labels_count (ds:List Nat) : (labels ds).length=prod ds := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    simp only [labels,prod]
    rw [flat_length (List.range d) _ (labels ds).length (fun a ha=>by simp)]
    simp [ih]

theorem prod_cap (ds:List Nat)(D:Nat)(h:∀ a∈ds,a≤D):
    prod ds≤D^ds.length := by
  induction ds with
  | nil=>simp [prod]
  | cons a ds ih=>
    simp only [prod,List.length_cons,Nat.pow_succ]
    calc
      a*prod ds ≤ D*(D^ds.length) :=
        Nat.mul_le_mul (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))
      _ = _ := Nat.mul_comm _ _

theorem log_cut_budget (j k d:Nat) (h:2^j≤(2^d)^k) : j≤d*k := by
  rw [←Nat.pow_mul] at h
  by_cases hh:j≤d*k
  · exact hh
  · have hc : 2^(d*k)<2^j := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

/-- Single-place cancellation cannot serve as Boolean zero support. -/
theorem mod_false_zero : 2%2=0 ∧ 0<2 := by decide

theorem exact_residue_zero (n M:Nat) (h:n<M)(hz:n%M=0):n=0 := by
  rw [Nat.mod_eq_of_lt h] at hz
  exact hz

#print axioms scale_sum
#print axioms pair_sum
#print axioms flat_length
#print axioms labels_count
#print axioms prod_cap
#print axioms log_cut_budget
#print axioms mod_false_zero
#print axioms exact_residue_zero
end ATG.Cut2804
