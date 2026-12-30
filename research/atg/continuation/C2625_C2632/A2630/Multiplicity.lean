import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace ATG.Cyclic2630

/-- Paid public common period L can be numerically huge, but the
distinct binary addresses require only its bitlength. -/
def addr (L e r : Nat) : Nat := e+r*L

theorem addr_mod (L e r : Nat) (he:e<L) : addr L e r % L = e := by
  simp [addr,Nat.add_mod,Nat.mod_eq_of_lt he]

theorem addr_inj {L e e' r r':Nat} (he:e<L) (he':e'<L)
    (h:addr L e r=addr L e' r') : e=e' ∧ r=r' := by
  have hh:=congrArg (fun x=>x%L) h
  change addr L e r % L = addr L e' r' % L at hh
  rw [addr_mod L e r he,addr_mod L e' r' he'] at hh
  subst e'
  unfold addr at h
  have hL:0<L:=by omega
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hL (Nat.add_left_cancel h)⟩

theorem addr_bound {L e r C : Nat} (he:e<L) (hr:r<C) :
    addr L e r<C*L := by
  unfold addr
  have h1:r*L+e<r*L+L:=Nat.add_lt_add_left he _
  have h2:(r+1)*L≤C*L:=Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,one_mul] at h2
  omega

theorem addr_eval {R:Type} [CommMonoid R] (u:R) (L e r:Nat)
    (hL:u^L=1) : u^(addr L e r)=u^e := by
  rw [addr,pow_add,pow_mul',hL,one_pow,mul_one]

/-- One geometric factor kills an entire public cyclic coordinate when
the common multiplicity C is zero in its counting ring. -/
theorem geom_zero {R:Type} [CommRing R] (u:R) (Q C:Nat)
    (hQ:u^Q=1) (hC:(C:R)=0) :
    (∑ r ∈ Finset.range C,u^(r*Q))=0 := by
  have h : (∑ r ∈ Finset.range C,u^(r*Q)) = ∑ _r ∈ Finset.range C,(1:R) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_mul',hQ,one_pow]
  rw [h]
  simpa using hC

theorem mixed_geom_zero {R I : Type} [CommRing R] [DecidableEq I]
    (u:R) (t:Finset I) (q:I→Nat) (C:Nat) (j:I) (hj:j∈t)
    (hQ:u^(q j)=1) (hC:(C:R)=0) :
    (∏ i ∈ t,∑ r ∈ Finset.range C,u^(r*q i))=0 := by
  exact Finset.prod_eq_zero hj (geom_zero u (q j) C hQ hC)

/-- Actual multiplicity lift: duplicate coefficients become distinct
witness addresses, while every public residue evaluation is unchanged. -/
theorem multiplicity_eval {R:Type} [CommRing R] (u:R) (L:Nat)
    (c:Nat→Nat) (D:Nat) (hL:u^L=1) :
    (∑ e ∈ Finset.range (D+1), ∑ r ∈ Finset.range (c e),u^(addr L e r)) =
      ∑ e ∈ Finset.range (D+1),(c e:R)*u^e := by
  apply Finset.sum_congr rfl
  intro e _
  simp only [addr_eval u L e _ hL,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- At a modularly nonzero parent value, an exact Boolean prefix split
always retains a nonzero child. Iterate only through actual fixed
prefix-restriction queries to recover a satisfying leaf. -/
theorem prefix_nonzero {R:Type} [AddMonoid R] (a b:R)
    (h:a+b≠0) : a≠0 ∨ b≠0 := by
  by_contra h'
  push_neg at h'
  exact h (by rw [h'.1,h'.2,zero_add])

/-- Tensor repetition cannot remove a content-divisibility zero: if
every base coefficient carries a factor c then every tensor
coordinate carries c^r under an r-fold product. -/
theorem tensor_content {R:Type} [CommMonoid R] {I:Type} [DecidableEq I]
    (s:Finset I) (c:R) (w:I→R) (h:∀ i∈s,c∣w i) :
    c^s.card ∣ ∏ i∈s,w i := by
  classical
  choose d hd using fun i : {i // i∈s}=>h i.1 i.2
  let f : I→R := fun i=>if hi:i∈s then d ⟨i,hi⟩ else 1
  refine ⟨∏ i∈s,f i,?_⟩
  rw [←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [f,dif_pos hi]
  exact hd ⟨i,hi⟩

#print axioms addr_mod
#print axioms addr_inj
#print axioms addr_bound
#print axioms addr_eval
#print axioms geom_zero
#print axioms mixed_geom_zero
#print axioms multiplicity_eval
#print axioms prefix_nonzero
#print axioms tensor_content
end ATG.Cyclic2630
