namespace ATG.G2244
open ATG.G2236
variable {α:Type} (zero:α)(add:α→α→α)

def vsum : List α→α
 | []=>zero
 | a::as=>add a (vsum as)

theorem sum_in_closed (V:α→Prop)
 (hz:V zero)(hc:∀a b,V a→V b→V (add a b))
 (xs:List α)(h:∀x∈xs,V x):V (vsum zero add xs) := by
 induction xs with
 | nil=>exact hz
 | cons a as ih=>
   change V (add a (vsum zero add as))
   exact hc a (vsum zero add as) (h a (by simp)) (ih (fun x hx=>h x (by simp[hx])))

theorem triangular_coeff_in_span
 (assoc:∀a b c,add (add a b) c=add a (add b c))
 (zright:∀a,add a zero=a)
 (cancel:∀a,add a a=zero)
 (V:α→Prop)(hz:V zero)(hc:∀a b,V a→V b→V (add a b))
 (coeff eval:Nat→α)(lower:Nat→List Nat)
 (lt:∀k i,i∈lower k→i<k)
 (ev:∀k,eval k=add (coeff k) (vsum zero add ((lower k).map coeff)))
 (h:∀k,V (eval k)):
 ∀k,V (coeff k) := by
 intro k
 induction k using Nat.strongRecOn with
 | ind k ih=>
   let s:=vsum zero add ((lower k).map coeff)
   have hs:V s:=sum_in_closed zero add V hz hc _ (by
     intro x hx
     obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
     exact ih i (lt k i hi))
   have he:coeff k=add (eval k) s := by
     change coeff k=add (eval k) (vsum zero add ((lower k).map coeff))
     rw[ev,assoc,cancel,zright]
   rw[he]
   exact hc _ _ (h k) hs

-- Each evaluation of a Boolean polynomial is a sum of those coefficient
-- vectors whose monomial support is contained in the supplied input.
theorem evaluation_in_span (V:α→Prop)
 (hz:V zero)(hc:∀a b,V a→V b→V (add a b))
 (coeff:Nat→α)(active:List Nat)(all:∀i∈active,V (coeff i)):
 V (vsum zero add (active.map coeff)) := by
 apply sum_in_closed zero add V hz hc
 intro x hx
 obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
 exact all i hi

-- Every checked symbolic coefficient representation is evaluated at the SAME
-- shared source parameter u. This forbids dropping the common shared label.
theorem shared_rank_receipt [BEq α][LawfulBEq α] {U:Type}
 (basis:U→List α)(chosen:U→List α)
 (assoc:∀a b c,add (add a b) c=add a (add b c))
 (comm:∀a b,add a b=add b a)
 (zz:∀a,add zero a=a)(cancel:∀a,add a a=zero)
 (defect:∀u,(basis u).length<(chosen u).length)
 (contains:∀u a,a∈chosen u→a∈sums zero add (basis u)):
 ∀u,¬(sums zero add (chosen u)).Nodup := by
 intro u
 exact rank_receipt_group zero add (basis u) (chosen u) assoc comm zz cancel (defect u) (contains u)

-- Concrete true nonlinear map may have zero affine coefficients yet a
-- nonzero quadratic finite difference at a sparse input.
def quad (a b:Bool):Bool:=a&&b
theorem quad_sparse_difference:
 quad false false ^^ quad true false ^^ quad false true ^^ quad true true=true := by decide

-- The moving basis v(u)=(1,u); shared copies coincide at every u, but
-- independent u values yield two distinct nonzero binary vectors.
def moving (u:Bool):Bool×Bool := (true,u)
def pairAdd (a b:Bool×Bool):Bool×Bool := (a.1 ^^ b.1,a.2 ^^ b.2)
theorem shared_dependent (u:Bool):¬(sums (false,false) pairAdd [moving u,moving u]).Nodup := by
 cases u <;> decide
theorem marginal_independent:(sums (false,false) pairAdd [moving false,moving true]).Nodup := by decide

#print axioms sum_in_closed
#print axioms triangular_coeff_in_span
#print axioms evaluation_in_span
#print axioms shared_rank_receipt
#print axioms quad_sparse_difference
#print axioms shared_dependent
#print axioms marginal_independent
end ATG.G2244
