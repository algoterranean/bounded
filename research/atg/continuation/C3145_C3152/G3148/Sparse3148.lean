import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
namespace ATG.Sparse3148

abbrev Mon := List Nat
abbrev Poly := List Mon

def monVal {R:Type*}[CommRing R](x:Nat→R)(m:Mon):R := (m.map x).prod
def polyVal {R:Type*}[CommRing R](x:Nat→R)(p:Poly):R := (p.map (monVal x)).sum

def mulMon (a b:Mon):Mon := (a++b).mergeSort (fun i j=>i≤j)

theorem mon_mul {R:Type*}[CommRing R](x:Nat→R)(a b:Mon):
    monVal x (mulMon a b)=monVal x a*monVal x b := by
  unfold monVal mulMon
  rw [((List.mergeSort_perm (a++b) (fun i j=>i≤j)).map x).prod_eq]
  simp

def toggle (p:Poly)(m:Mon):Poly := if m∈p then p.erase m else m::p

theorem erase_val {R:Type*}[CommRing R](x:Nat→R)(m:Mon)(p:Poly)
    (h:m∈p):polyVal x (p.erase m)+monVal x m=polyVal x p := by
  induction p with
  | nil => simp at h
  | cons a as ih =>
    by_cases he:a=m
    · subst a
      simp [polyVal,add_comm]
    · have hm:m∈as:=by
        rcases List.mem_cons.mp h with h|h
        · exact False.elim (he h.symm)
        · exact h
      have hh:=ih hm
      rw [List.erase_cons_tail (by simpa using he)]
      simp only [polyVal,List.map_cons,List.sum_cons] at *
      rw [add_assoc,hh]

theorem toggle_val {R:Type*}[CommRing R](x:Nat→R)(h2:(2:R)=0)(p:Poly)(m:Mon):
    polyVal x (toggle p m)=polyVal x p+monVal x m := by
  unfold toggle
  split
  · rename_i h
    have he:=erase_val x m p h
    have hz:monVal x m+monVal x m=0:=by
      rw [←two_mul,h2,zero_mul]
    rw [←he,add_assoc,hz,add_zero]
  · simp [polyVal,add_comm]

def xorList (p q:Poly):Poly := q.foldl toggle p

theorem xorList_val {R:Type*}[CommRing R](x:Nat→R)(h2:(2:R)=0)(p q:Poly):
    polyVal x (xorList p q)=polyVal x p+polyVal x q := by
  induction q generalizing p with
  | nil => simp [xorList,polyVal]
  | cons m ms ih =>
    change polyVal x (xorList (toggle p m) ms)=_
    rw [ih,toggle_val x h2]
    simp [polyVal,add_assoc]

def products (p q:Poly):Poly := p.flatMap (fun a=>q.map (mulMon a))

theorem map_mul_val {R:Type*}[CommRing R](x:Nat→R)(a:Mon)(q:Poly):
    polyVal x (q.map (mulMon a))=monVal x a*polyVal x q := by
  induction q with
  | nil => simp [polyVal]
  | cons b bs ih =>
    simp only [List.map_cons]
    change monVal x (mulMon a b)+polyVal x (bs.map (mulMon a))=_
    rw [mon_mul,ih]
    simp [polyVal,mul_add]

theorem products_val {R:Type*}[CommRing R](x:Nat→R)(p q:Poly):
    polyVal x (products p q)=polyVal x p*polyVal x q := by
  induction p with
  | nil => simp [products,polyVal]
  | cons a as ih =>
    have hval (s t:Poly):polyVal x (s++t)=polyVal x s+polyVal x t := by
      simp [polyVal]
    change polyVal x (q.map (mulMon a)++products as q)=_
    rw [hval,map_mul_val,ih]
    simp [polyVal,add_mul]

def accumulate (p:Poly)(pairs:List (Poly×Poly)):Poly :=
    pairs.foldl (fun s (a,b)=>xorList s (products a b)) p

def target {R:Type*}[CommRing R](x:Nat→R)(pairs:List (Poly×Poly)):R :=
    (pairs.map (fun (a,b)=>polyVal x a*polyVal x b)).sum

theorem accumulate_val {R:Type*}[CommRing R](x:Nat→R)(h2:(2:R)=0)
    (p:Poly)(pairs:List (Poly×Poly)):
    polyVal x (accumulate p pairs)=polyVal x p+target x pairs := by
  induction pairs generalizing p with
  | nil => simp [accumulate,target]
  | cons pair ps ih =>
    obtain ⟨a,b⟩:=pair
    change polyVal x (accumulate (xorList p (products a b)) ps)=_
    rw [ih,xorList_val x h2,products_val]
    simp [target,add_assoc]

/-- Actual sparse identity check sound over every char2 commutative ring,
    including the full formal polynomial ring. Repeated variable indices
    are not collapsed to Boolean monomials. -/
theorem exact_sparse_sound {R:Type*}[CommRing R](x:Nat→R)(h2:(2:R)=0)
    (pairs:List (Poly×Poly))(h:accumulate [] pairs=[[]]):
    target x pairs=1 := by
  have hh:=accumulate_val x h2 [] pairs
  rw [h] at hh
  simpa [polyVal,monVal] using hh.symm

/-- At a common zero of the equations, sparse proof cannot check. -/
theorem common_zero_reject {R:Type*}[CommRing R][Nontrivial R]
    (x:Nat→R)(h2:(2:R)=0)(pairs:List (Poly×Poly))
    (hz:∀ z∈pairs,polyVal x z.2=0):
    accumulate [] pairs≠[[]] := by
  intro h
  have H:=exact_sparse_sound x h2 pairs h
  have hzero:target x pairs=0:=by
    unfold target
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨z,hz0,rfl⟩:=List.mem_map.mp hv
    simp [hz z hz0]
  rw [hzero] at H
  exact zero_ne_one H

#print axioms mon_mul
#print axioms toggle_val
#print axioms xorList_val
#print axioms products_val
#print axioms accumulate_val
#print axioms exact_sparse_sound
#print axioms common_zero_reject
end ATG.Sparse3148
