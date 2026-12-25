import PaperIVBalancedRank1077
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.ProdSigma

namespace ATG.PaperIVBalanced1077

variable {α : Type*} [DecidableEq α] {m : Nat}

theorem fiber_length_cons (zero : α) (R : System α m) (os : List (Occ m))
    (o : Occ m) (a : α) :
    (fiber zero R (o::os) a).length=(fiber zero R os a).length+
      (if originOf zero R o=a then 1 else 0) := by
  by_cases h : originOf zero R o=a <;> simp [fiber,h,Nat.add_comm]

theorem sum_fiber_length_cons (zero : α) (R : System α m) (os : List (Occ m))
    (o : Occ m) (roots : List α) :
    (roots.map (fun a=>(fiber zero R (o::os) a).length)).sum=
    (roots.map (fun a=>(fiber zero R os a).length)).sum+
      (roots.map (fun a=>if originOf zero R o=a then 1 else 0)).sum := by
  induction roots with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,fiber_length_cons]
    omega

theorem root_hit_zero (roots : List α) (a : α) (h : a∉roots) :
    (roots.map (fun b=>if a=b then 1 else 0)).sum=0 := by
  induction roots with
  | nil => rfl
  | cons b l ih =>
    have hab : a≠b:=fun he=>h (by simp [he])
    have hl : a∉l:=fun hm=>h (List.mem_cons_of_mem _ hm)
    simp [hab,ih hl]

theorem root_hit_one (roots : List α) (a : α) (h : a∈roots) (hn : roots.Nodup) :
    (roots.map (fun b=>if a=b then 1 else 0)).sum=1 := by
  induction roots with
  | nil => simp at h
  | cons b l ih =>
    have htail := (List.nodup_cons.mp hn).2
    by_cases he : a=b
    · subst b
      simp [root_hit_zero l a (List.nodup_cons.mp hn).1]
    · have hl : a∈l:=(List.mem_cons.mp h).resolve_left he
      simp [he,ih hl htail]

theorem fiber_sum_length (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (hr : roots.Nodup)
    (hcover : ∀ o∈os, originOf zero R o∈roots) :
    (roots.map (fun a=>(fiber zero R os a).length)).sum=os.length := by
  induction os with
  | nil =>
    have h : ∀ a : α, (fiber zero R [] a).length=0:=fun _=>rfl
    simp [h]
  | cons o l ih =>
    rw [sum_fiber_length_cons,ih (fun a ha=>hcover a (List.mem_cons_of_mem _ ha)),
      root_hit_one roots _ (hcover o (by simp)) hr]
    rfl

theorem eq_edges_exact_length (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (hr : roots.Nodup)
    (hcover : ∀ o∈os,originOf zero R o∈roots) :
    (eqEdges zero R roots os).length=os.length := by
  unfold eqEdges
  rw [List.length_flatMap]
  have he : (fun a : α => (links (.inl a) (fiber zero R os a)).length) =
      fun a : α => (fiber zero R os a).length := by funext a; exact links_length _ _
  change (roots.map (fun a : α => (links (.inl a) (fiber zero R os a)).length)).sum=os.length
  rw [he]
  exact fiber_sum_length zero R roots os hr hcover

theorem all_rows_exact_length (zero : α) (R : System α m) (rs : List (Fin m))
    (roots : List α) (os : List (Occ m)) (hr : roots.Nodup)
    (hc : ∀ o∈os,originOf zero R o∈roots) :
    (allRows zero R rs roots os).length=rs.length+os.length := by
  simp [allRows,eq_edges_exact_length zero R roots os hr hc]

/-- Literal finite enumerations with no conditional existence
of a bounded-occurrence layout: use fixed three-slot padding. -/
def rootList (n : Nat) : List (Fin n) := List.finRange n

def occurrenceList (m : Nat) : List (Occ m) :=
  (List.finRange m) ×ˢ ((List.finRange 3) ×ˢ [false,true])

theorem rootList_nodup (n : Nat) : (rootList n).Nodup:=List.nodup_finRange n
theorem rootList_covers (n : Nat) (a : Fin n) : a∈rootList n := by simp [rootList]
theorem occurrenceList_nodup (m : Nat) : (occurrenceList m).Nodup:=
  (List.nodup_finRange m).product ((List.nodup_finRange 3).product (by decide))
theorem occurrenceList_covers (m : Nat) (o : Occ m) : o∈occurrenceList m := by
  rcases o with ⟨r,j,b⟩
  rw [occurrenceList,List.mem_product,List.mem_product]
  refine ⟨List.mem_finRange r,List.mem_finRange j,?_⟩
  cases b <;> simp

theorem occurrenceList_length (m : Nat) : (occurrenceList m).length=6*m := by
  simp [occurrenceList,List.length_product,Nat.mul_comm,Nat.mul_assoc]

theorem variable_cardinality (n m : Nat) : Fintype.card (Variable (Fin n) m)=n+6*m := by
  simp [Variable,Occ,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm,Nat.mul_assoc]

def canonicalRows {n m : Nat} (zero : Fin n) (R : System (Fin n) m) :
    List (Polynomial (Variable (Fin n) m)) :=
  allRows zero R (List.finRange m) (rootList n) (occurrenceList m)

theorem canonical_size {n m : Nat} (zero : Fin n) (R : System (Fin n) m) :
    (canonicalRows zero R).length=7*m := by
  rw [canonicalRows,all_rows_exact_length _ _ _ _ _ (rootList_nodup _) (fun o _=>rootList_covers _ _),
    List.length_finRange,occurrenceList_length]
  omega

theorem canonical_sparsity {n m : Nat} (zero : Fin n) (R : System (Fin n) m) :
    (∀ v,rowIncidence v (canonicalRows zero R)≤3) ∧
      ∀ p∈canonicalRows zero R,p.length≤3 := by
  refine ⟨?_,?_⟩
  · intro v
    exact whole_degree_le_three _ _ _ _ _ (List.nodup_finRange _) (rootList_nodup _)
      (occurrenceList_nodup _) v
  · intro p hp
    exact whole_rows_le_three _ _ _ _ _ p hp

/-- Fully instantiated finite reduction: no assumed external packing,
factorization, sparsity, or projective point witness correspondence. -/
theorem canonical_coordinate_equivalence {n m : Nat} (zero : Fin n) (R : System (Fin n) m) :
    (∃ x,SourcePoint R x) ↔ ∃ W,CoordinatePoint (canonicalRows zero R) W :=
  sparse_coordinate_totality_iff _ _ _ _ _ (fun r=>by simp) (rootList_covers _) (occurrenceList_covers _)

#print axioms fiber_length_cons
#print axioms sum_fiber_length_cons
#print axioms root_hit_zero
#print axioms root_hit_one
#print axioms fiber_sum_length
#print axioms eq_edges_exact_length
#print axioms all_rows_exact_length
#print axioms rootList_nodup
#print axioms rootList_covers
#print axioms occurrenceList_nodup
#print axioms occurrenceList_covers
#print axioms occurrenceList_length
#print axioms variable_cardinality
#print axioms canonical_size
#print axioms canonical_sparsity
#print axioms canonical_coordinate_equivalence
end ATG.PaperIVBalanced1077
