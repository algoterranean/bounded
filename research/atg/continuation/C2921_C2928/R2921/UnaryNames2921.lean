import PaperII
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ATG.PaperII.R2921

def costs (f : CNF) : List Nat := f.flatten.map (fun l=>l.zeroBasedName+1)
def support (f : CNF) : List Nat := (costs f).dedup.mergeSort (·≤·)

theorem literal_cost (ls : List Literal) :
    3*(ls.map (fun l=>l.zeroBasedName+1)).sum ≤ ((ls.map encodeLiteral).flatten).length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,RawParser.literal_length,Nat.mul_add]
    omega

theorem formula_cost (f : CNF) :
    3*(costs f).sum ≤ (encodeCNF f).length := by
  have h : 3*(costs f).sum ≤ ((f.map encodeClause).flatten).length := by
    induction f with
    | nil=>simp [costs]
    | cons c f ih =>
      have hc := literal_cost c
      simp only [costs,List.flatten_cons,List.map_append,List.sum_append,Nat.mul_add,List.map_cons,List.length_append] at *
      have he : (encodeClause c).length=tokenOpen.length+((c.map encodeLiteral).flatten).length+tokenClose.length := by simp [encodeClause,Nat.add_assoc]
      rw [he]
      omega
  unfold encodeCNF
  simp only [List.length_append]
  omega

theorem sublist_sum {a b : List Nat} (h : a.Sublist b) : a.sum≤b.sum := by
  induction h with
  | slnil => simp
  | cons x h ih => simp; omega
  | cons₂ x h ih => simp; omega

theorem support_sum (f : CNF) : (support f).sum ≤ (costs f).sum := by
  unfold support
  rw [(List.mergeSort_perm _ _).sum_eq]
  exact sublist_sum (List.dedup_sublist _)

theorem lower_from (k : Nat) (l : List Nat) (h : l.Pairwise (·≤·))
    (hn : l.Nodup) (hk : ∀ x ∈ l,k≤x) :
    l.length*(2*k+l.length-1) ≤ 2*l.sum := by
  induction l generalizing k with
  | nil=>simp
  | cons x xs ih =>
    have h' := List.pairwise_cons.mp h
    have hn' := List.nodup_cons.mp hn
    have hkx := hk x (by simp)
    have ht : ∀ y ∈ xs,k+1≤y := by
      intro y hy
      have hxy := h'.1 y hy
      have hne : x≠y := fun h => hn'.1 (h ▸ hy)
      omega
    have hi := ih (k+1) h'.2 hn'.2 ht
    simp only [List.length_cons,List.sum_cons,Nat.mul_add] at *
    have he : 2*k+2*1+xs.length-1=2*k+xs.length+1 := by omega
    rw [he] at hi
    rw [show 2*k+(xs.length+1)-1=2*k+xs.length by omega,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_one] at hi
    omega

theorem support_quadratic (f : CNF) :
    3*((support f).length*((support f).length+1)) ≤ 2*(encodeCNF f).length := by
  have hp : (support f).Pairwise (·≤·) := by
    unfold support
    exact List.pairwise_mergeSort' _ _
  have hn : (support f).Nodup := by
    unfold support
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  have hk : ∀ x∈support f,1≤x := by
    intro x hx
    unfold support at hx
    have hx' := (List.mergeSort_perm _ _).mem_iff.mp hx
    have hx'' := List.mem_dedup.mp hx'
    unfold costs at hx''
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx''
    omega
  have hi := lower_from 1 (support f) hp hn hk
  have hs := support_sum f
  have hf := formula_cost f
  rw [show 2*1+(support f).length-1 = (support f).length+1 by omega] at hi
  omega

theorem raw_support_quadratic {w : Word} {f : CNF}
    (hp : RawParser.parse w=some f) :
    3*((support f).length*((support f).length+1))≤2*w.length := by
  rw [←RawParser.parse_sound hp]
  exact support_quadratic f

#print axioms literal_cost
#print axioms formula_cost
#print axioms sublist_sum
#print axioms support_sum
#print axioms lower_from
#print axioms support_quadratic
#print axioms raw_support_quadratic
end ATG.PaperII.R2921
