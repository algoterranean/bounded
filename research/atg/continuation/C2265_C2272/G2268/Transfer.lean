import Std
namespace ATG.G2268
def nprod : List Nat→Nat
 | []=>1
 | x::xs=>x*nprod xs
def vcount (p:Nat):List Nat→Nat
 | []=>0
 | x::xs=>(if p∣x then 1 else 0)+vcount p xs
def ucount (p:Nat):List Nat→Nat
 | []=>0
 | x::xs=>(if p∣x then 0 else 1)+ucount p xs

theorem count_partition (p:Nat)(L:List Nat):vcount p L+ucount p L=L.length := by
 induction L with
 | nil=>rfl
 | cons x xs ih=>by_cases h:p∣x <;> simp[vcount,ucount,h] <;> omega

theorem divisibility_count (p:Nat)(L:List Nat):p^(vcount p L)∣nprod L := by
 induction L with
 | nil=>simp[nprod,vcount]
 | cons x xs ih=>
   by_cases h:p∣x
   · simp only[vcount,nprod,h,if_true]
     rw[Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm (p^vcount p xs) p]
     exact Nat.mul_dvd_mul h ih
   · simp only[vcount,nprod,h,if_false,Nat.zero_add]
     exact Nat.dvd_trans ih (Nat.dvd_mul_left (nprod xs) x)

-- If at most r monochromatic ordered segments have unit weights and
-- there are >=r+s segments, their product vanishes at precision p^s.
theorem precision_truncate (p r s:Nat)(L:List Nat)
 (units:ucount p L≤r)(len:r+s≤L.length):p^s∣nprod L := by
 have hc:=count_partition p L
 have hs:s≤vcount p L:=by omega
 exact Nat.dvd_trans (Nat.pow_dvd_pow p hs) (divisibility_count p L)

theorem combined_precision (p ra rb s:Nat)(A B:List Nat)
 (ha:ucount p A≤ra)(hb:ucount p B≤rb)
 (hlen:ra+rb+s≤A.length+B.length):p^s∣nprod A*nprod B := by
 have h1:=count_partition p A
 have h2:=count_partition p B
 have hs:s≤vcount p A+vcount p B:=by omega
 exact Nat.dvd_trans (Nat.pow_dvd_pow p hs) (by
   rw[Nat.pow_add]
   exact Nat.mul_dvd_mul (divisibility_count p A) (divisibility_count p B))

-- Ordered paths give upper triangular sampled submatrices, including
-- nonconsecutive runs of the same color, because later starts are at
-- or after each earlier end and the transfer is strictly topological.
theorem ordered_minor_zero {α:Type}(A:Nat→Nat→α)(z:α)
 (strict:∀i j,j≤i→A i j=z)
 (start finish:Nat→Nat) (ordered:∀i j,i<j→finish i≤start j):
 ∀i j,i<j→A (start j) (finish i)=z := by
 intro i j h
 exact strict _ _ (ordered i j h)

-- Formal support for an exact factor-width argument: if the verified
-- upper triangular minor has diagonal product as determinant, then a
-- vanished determinant forces exactly this path factor to vanish.
theorem ordered_product_zero (L:List Nat)(d M:Nat)
 (triangular:nprod L=d)(minorZero:d%M=0):nprod L%M=0 := by
 rw[triangular,minorZero]

-- The exact precision threshold is attained by r unit factors and s-1
-- p factors; no lower threshold follows from counting unit segments.
theorem replicate_prod (p s:Nat):nprod (List.replicate s p)=p^s := by
 induction s with
 | zero=>rfl
 | succ s ih=>simp[List.replicate_succ,nprod,ih,Nat.pow_succ,Nat.mul_comm]

theorem sharp_product (p r s:Nat):
 nprod (List.replicate r 1 ++ List.replicate s p)=p^s := by
 induction r with
 | zero=>simpa using replicate_prod p s
 | succ r ih=>simp[List.replicate_succ,nprod,ih]

#print axioms count_partition
#print axioms divisibility_count
#print axioms precision_truncate
#print axioms combined_precision
#print axioms ordered_minor_zero
#print axioms ordered_product_zero
#print axioms replicate_prod
#print axioms sharp_product
end ATG.G2268
