import FivePowerQuotient

/- Actual flat coefficient words over F5. The implicit leading monic
coefficient is one; one stored entry per lower coefficient. Root word
stores the actual ordinary representative of the quotient element.
The equation is actual ring arithmetic here; bounded-language packed
arithmetic verifier remains a separate obligation. -/
namespace ATG.FiveFlatCode
open Polynomial ATG.FivePowerQuotient
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def coeffPoly : List F5 → F5[X]
  | [] => 0
  | a::cs => C a + X * coeffPoly cs

theorem coeffPoly_zeros (m : Nat) : coeffPoly (List.replicate m (0:F5))=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,coeffPoly,ih]

theorem coeffPoly_degree_lt (cs : List F5) (h : cs≠[]) :
    (coeffPoly cs).natDegree < cs.length := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil => simp [coeffPoly]
    | cons a as =>
      have hp := ih (by simp)
      have hm := natDegree_mul_le (p:=(X:F5[X])) (q:=coeffPoly (a::as))
      have ha := natDegree_add_le (C c) ((X:F5[X])*coeffPoly (a::as))
      simp only [natDegree_X,natDegree_C] at hm ha
      simp only [coeffPoly,List.length_cons] at *
      omega

def modulus (cs : List F5) : F5[X] :=
  X^cs.length + coeffPoly cs

theorem modulus_degree (cs : List F5) (h : cs≠[]) :
    (modulus cs).natDegree=cs.length := by
  unfold modulus
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    exact coeffPoly_degree_lt cs h

/-- Literal coefficient-word relation, allowing even reducible monic moduli.
No hidden field access or pre-given root; actual repeated-squaring arithmetic
can be checked in a subsequent bounded-language implementation. -/
def FlatWitness (n : Nat) (cs rs : List F5) : Prop :=
  cs≠[] ∧ rs.length≤cs.length ∧
    (AdjoinRoot.mk (modulus cs) (coeffPoly rs))^(2^(n+1))=2

theorem flat_witness_lower (n : Nat) (cs rs : List F5) (h : FlatWitness n cs rs) :
    2^(n+1)≤cs.length := by
  have hd := modulus_degree cs h.1
  have hp : 0<(modulus cs).natDegree := by
    rw [hd]; exact List.length_pos_iff_ne_nil.mpr h.1
  have hh := quotient_degree_lower hp (n+1) (AdjoinRoot.mk (modulus cs) (coeffPoly rs))
    (Or.inl h.2.2)
  simpa [hd] using hh

def exactModulusWord (n : Nat) : List F5 :=
  (-2:F5) :: List.replicate (2^(n+1)-1) 0

def exactRootWord : List F5 := [0,1]

theorem exact_modulus_length (n : Nat) : (exactModulusWord n).length=2^(n+1) := by
  simp [exactModulusWord]
  have hp : 0<(2:Nat)^(n+1) := by positivity
  omega

theorem exact_modulus (n : Nat) : modulus (exactModulusWord n)=X^(2^(n+1))-C 2 := by
  unfold modulus
  rw [exact_modulus_length]
  simp [exactModulusWord,coeffPoly,coeffPoly_zeros,sub_eq_add_neg]

theorem exact_root_poly : coeffPoly exactRootWord=X := by simp [exactRootWord,coeffPoly]

theorem exact_flat_witness (n : Nat) : FlatWitness n (exactModulusWord n) exactRootWord := by
  have hlen := exact_modulus_length n
  refine ⟨by simp [exactModulusWord],?_,?_⟩
  · rw [hlen]
    simp [exactRootWord]
    rw [pow_succ]
    have h : 0<(2:Nat)^n := by positivity
    omega
  · rw [exact_root_poly,AdjoinRoot.mk_X]
    have hh : AdjoinRoot.mk (modulus (exactModulusWord n)) (modulus (exactModulusWord n))=0 :=
      (AdjoinRoot.mk_eq_zero).mpr dvd_rfl
    conv at hh => enter [1,2]; rw [exact_modulus]
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_ofNat] at hh
    exact sub_eq_zero.mp hh

/-- Sharp literal coefficient-word minimum, not just a field-only lower:
a positive-degree quotient with this root may be reducible, but cannot
have fewer coefficients; a monic irreducible binomial realizes the bound. -/
theorem exact_flat_minimum (n : Nat) :
    (∃ cs rs, FlatWitness n cs rs ∧ cs.length=2^(n+1)) ∧
    (∀ cs rs, FlatWitness n cs rs → 2^(n+1)≤cs.length) :=
  ⟨⟨exactModulusWord n,exactRootWord,exact_flat_witness n,exact_modulus_length n⟩,
    flat_witness_lower n⟩

#print axioms coeffPoly_zeros
#print axioms coeffPoly_degree_lt
#print axioms modulus_degree
#print axioms flat_witness_lower
#print axioms exact_modulus_length
#print axioms exact_modulus
#print axioms exact_root_poly
#print axioms exact_flat_witness
#print axioms exact_flat_minimum
end
end ATG.FiveFlatCode
