import PaperII
import Init.Data.List.Sort.Lemmas
namespace Z2851
open ATG.PaperII

def uniqueNames : List Nat→List Nat
| []=>[]
| a::xs=>if a∈xs then uniqueNames xs else a::uniqueNames xs

theorem unique_mem (xs:List Nat)(i:Nat):i∈uniqueNames xs↔i∈xs:=by
  induction xs with
  | nil=>simp [uniqueNames]
  | cons a xs ih=>
    simp only [uniqueNames]
    split
    · rename_i h
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · intro hi
        rcases hi with e|hi
        · simpa [e] using h
        · exact hi
    · simp [ih]

theorem unique_nodup (xs:List Nat):(uniqueNames xs).Nodup:=by
  induction xs with
  | nil=>simp [uniqueNames]
  | cons a xs ih=>
    simp only [uniqueNames]
    split
    · exact ih
    · rename_i h
      simp [unique_mem,ih,h]

def weights (xs:List Nat):Nat := (xs.map Nat.succ).sum
theorem unique_weight (xs:List Nat):weights (uniqueNames xs)≤weights xs:=by
  induction xs with
  | nil=>exact Nat.le_refl _
  | cons a xs ih=>
    simp only [uniqueNames]
    split <;> simp [weights] at ih ⊢ <;> omega

-- For a strictly increasing list of nonnegative names ≥m, weight≥
-- m*length + triangular(length). Shape avoids division by two.
theorem sorted_weight (xs:List Nat)(m:Nat)
    (hs:xs.Pairwise (·<·))(hm:∀i∈xs,m≤i):
    xs.length*(xs.length+1)+2*m*xs.length≤2*weights xs:=by
  induction xs generalizing m with
  | nil=>simp [weights]
  | cons a xs ih=>
    rw [List.pairwise_cons] at hs
    have ha:m≤a:=hm a (by simp)
    have htail:∀i∈xs,m+1≤i:=by
      intro i hi
      have hi':a<i:=hs.1 i hi
      omega
    have h := ih (m+1) hs.2 htail
    simp only [List.length_cons,weights,List.map_cons,List.sum_cons] at h ⊢
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
    omega

theorem strict_of_sorted (ys:List Nat)(hy:ys.Nodup)
    (hs:ys.Pairwise (fun a b=>a≤b)):ys.Pairwise (·<·):=by
  induction ys with
  | nil=>simp
  | cons a ys ih=>
    rw [List.pairwise_cons] at hs ⊢
    simp only [List.nodup_cons] at hy
    refine ⟨?_,ih hy.2 hs.2⟩
    intro b hb
    have hab:a≤b:=hs.1 b hb
    have hne:a≠b:=by intro he;apply hy.1;simpa [he] using hb
    omega

theorem sum_append_nat (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.add_assoc]
theorem sum_perm_nat {xs ys:List Nat}(hp:xs.Perm ys):xs.sum=ys.sum:=by
  induction hp with
  | nil=>rfl
  | cons x h ih=>simp [ih]
  | swap x y zs=>simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | trans _ _ ih1 ih2=>exact ih1.trans ih2

theorem distinct_weight (xs:List Nat)(h:xs.Nodup):
    xs.length*(xs.length+1)≤2*weights xs:=by
  let ys:=xs.mergeSort (fun a b=>decide (a≤b))
  have hp:ys.Perm xs:=List.mergeSort_perm _ _
  have hy:ys.Nodup:=hp.nodup_iff.mpr h
  have hs:ys.Pairwise (fun a b=>a≤b):=by
    have hh:=List.pairwise_mergeSort
      (le:=fun a b:Nat=>decide (a≤b))
      (by intro a b c hab hbc; simp_all;omega)
      (by intro a b; simp;omega) xs
    simpa [ys] using hh
  have hstrict:=strict_of_sorted ys hy hs
  have hb:=sorted_weight ys 0 hstrict (fun _ _=>Nat.zero_le _)
  have hw:weights ys=weights xs:=by
    unfold weights
    exact sum_perm_nat (hp.map Nat.succ)
  rwa [hp.length_eq,hw,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at hb

def names (f:CNF):List Nat:=f.flatMap (fun c=>c.map Literal.zeroBasedName)
def count (f:CNF):Nat:=(uniqueNames (names f)).length

theorem raw_clause_weight (c:List Literal):
    3*weights (c.map Literal.zeroBasedName)≤(encodeClause c).length:=by
  have hh:3*weights (c.map Literal.zeroBasedName)≤((c.map encodeLiteral).flatten).length:=by
    induction c with
    | nil=>exact Nat.le_refl _
    | cons l c ih=>
      simp only [weights,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append] at ih ⊢
      rw [RawParser.literal_length]
      omega
  rw [encodeClause,List.length_append,List.length_append]
  omega

theorem raw_formula_weight (f:CNF):
    3*weights (names f)≤(encodeCNF f).length:=by
  have hh:3*weights (names f)≤((f.map encodeClause).flatten).length:=by
    induction f with
    | nil=>exact Nat.le_refl _
    | cons c f ih=>
      have hc:=raw_clause_weight c
      simp only [names,List.flatMap_cons,weights,List.map_append,sum_append_nat,
        List.map_cons,List.flatten_cons,List.length_append] at ih ⊢
      simp only [weights] at hc
      omega
  rw [encodeCNF,List.length_append]
  omega

theorem native_sparse_bound (f:CNF):
    3*count f*(count f+1)≤2*(encodeCNF f).length:=by
  have h0:=distinct_weight (uniqueNames (names f)) (unique_nodup _)
  have h1:=unique_weight (names f)
  have h2:=raw_formula_weight f
  unfold count
  rw [Nat.mul_assoc]
  omega

#print axioms unique_mem
#print axioms unique_nodup
#print axioms unique_weight
#print axioms sorted_weight
#print axioms distinct_weight
#print axioms raw_formula_weight
#print axioms native_sparse_bound
end Z2851
