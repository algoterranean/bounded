import FiveFlatCode

/-! Actual finite coefficient-list certificates of repeated squaring modulo a
literal monic F5 polynomial. Each step is an ordinary polynomial equality with
an explicitly supplied quotient word, not a call to an irreducibility oracle.
Literal bounded-language encoding of the multiplication checks remains open. -/
namespace ATG.FiveSquaringRecord
open Polynomial ATG.FivePowerQuotient ATG.FiveFlatCode
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def row (rs : List (List F5)) (i : Nat) : List F5 := rs.getD i []

/-- n+1 actual squaring steps, with complete rows and quotient words.
The last row is literally the constant polynomial 2. -/
def RecordOK (n : Nat) (cs : List F5) (rs qs : List (List F5)) : Prop :=
  cs≠[] ∧ rs.length=n+2 ∧ qs.length=n+1 ∧
  (∀ r∈rs,r.length≤cs.length) ∧
  (∀ q∈qs,q.length≤cs.length) ∧
  (∀ i<n+1, (coeffPoly (row rs i))^2 =
    coeffPoly (row rs (i+1)) + coeffPoly (row qs i)*modulus cs) ∧
  coeffPoly (row rs (n+1))=C 2

theorem record_implies_root (n : Nat) (cs : List F5) (rs qs : List (List F5))
    (h : RecordOK n cs rs qs) :
    (AdjoinRoot.mk (modulus cs) (coeffPoly (row rs 0)))^(2^(n+1))=2 := by
  let f := modulus cs
  let r (i : Nat) : AdjoinRoot f := AdjoinRoot.mk f (coeffPoly (row rs i))
  have hz : AdjoinRoot.mk f f=0 := (AdjoinRoot.mk_eq_zero).mpr dvd_rfl
  have hs : ∀ i<n+1, r (i+1) = (r i)^2 := by
    intro i hi
    have he := congrArg (AdjoinRoot.mk f) (h.2.2.2.2.2.1 i hi)
    rw [map_pow,map_add,map_mul] at he
    change r i ^ 2 = r (i+1) + AdjoinRoot.mk f (coeffPoly (row qs i))*AdjoinRoot.mk f f at he
    rw [hz,mul_zero,add_zero] at he
    exact he.symm
  have hp : ∀ i≤n+1, r i=(r 0)^(2^i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [hs i (by omega),ih (by omega),←pow_mul,pow_succ]
  have hf : r (n+1)=2 := by
    unfold r
    rw [h.2.2.2.2.2.2,AdjoinRoot.mk_C,map_ofNat]
  exact (hp (n+1) (by omega)).symm.trans hf

theorem record_degree_lower (n : Nat) (cs : List F5) (rs qs : List (List F5))
    (h : RecordOK n cs rs qs) : 2^(n+1) ≤ cs.length := by
  have hd := modulus_degree cs h.1
  have hp : 0 < (modulus cs).natDegree := by
    rw [hd]; exact List.length_pos_iff_ne_nil.mpr h.1
  have hh := quotient_degree_lower hp (n+1)
    (AdjoinRoot.mk (modulus cs) (coeffPoly (row rs 0)))
    (Or.inl (record_implies_root n cs rs qs h))
  simpa [hd] using hh

theorem coeffPoly_monomial_word (k : Nat) :
    coeffPoly (List.replicate k (0:F5) ++ [1])=X^k := by
  induction k with
  | zero => simp [coeffPoly]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,coeffPoly,C_0,zero_add,ih]
    rw [pow_succ,mul_comm]

def powRow (n i : Nat) : List F5 :=
  if i≤n then List.replicate (2^i) 0 ++ [1] else [2]
def quotientRow (n i : Nat) : List F5 := if i=n then [1] else []

theorem powRow_poly (n i : Nat) :
    coeffPoly (powRow n i) = if i≤n then X^(2^i) else C (2:F5) := by
  unfold powRow
  split
  · exact coeffPoly_monomial_word _
  · simp [coeffPoly]

theorem powRow_bound (n i : Nat) :
    (powRow n i).length ≤ 2^(n+1) := by
  unfold powRow
  split
  · rename_i hi
    simp
    have h := Nat.pow_le_pow_right (by decide : 0<2) hi
    rw [pow_succ]
    have hpos : 0 < (2:Nat)^n := by positivity
    omega
  · simp
    exact Nat.one_le_pow' (n+1) 1

theorem quotientRow_bound (n i : Nat) :
    (quotientRow n i).length≤2^(n+1) := by
  unfold quotientRow
  split
  · simp
    exact Nat.one_le_pow' (n+1) 1
  · simp

theorem actual_squaring_step (n i : Nat) (hi : i<n+1) :
    (coeffPoly (powRow n i))^2 = coeffPoly (powRow n (i+1))+
      coeffPoly (quotientRow n i)*modulus (exactModulusWord n) := by
  rw [powRow_poly,powRow_poly,if_pos (by omega : i≤n)]
  by_cases h : i=n
  · subst i
    rw [if_neg (by omega : ¬n+1≤n),quotientRow,if_pos rfl,exact_modulus]
    simp only [coeffPoly,C_1,mul_zero,add_zero,one_mul]
    rw [←pow_mul,←pow_succ]
    ring
  · rw [if_pos (by omega : i+1≤n),quotientRow,if_neg h]
    simp [coeffPoly,pow_succ,pow_mul]

def records (n : Nat) : List (List F5) :=
  List.ofFn (fun i : Fin (n+2) => powRow n i)
def quotients (n : Nat) : List (List F5) :=
  List.ofFn (fun i : Fin (n+1) => quotientRow n i)

theorem records_row (n i : Nat) (hi : i<n+2) : row (records n) i=powRow n i := by
  unfold row records List.getD
  rw [List.getElem?_ofFn]
  simp only [hi,dif_pos,Option.getD_some]

theorem quotients_row (n i : Nat) (hi : i<n+1) : row (quotients n) i=quotientRow n i := by
  unfold row quotients List.getD
  rw [List.getElem?_ofFn]
  simp only [hi,dif_pos,Option.getD_some]

theorem exact_record (n : Nat) :
    RecordOK n (exactModulusWord n) (records n) (quotients n) := by
  refine ⟨by simp [exactModulusWord],by simp [records],by simp [quotients],?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rw [exact_modulus_length]
    exact powRow_bound n i
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rw [exact_modulus_length]
    exact quotientRow_bound n i
  · intro i hi
    rw [records_row n i (by omega),records_row n (i+1) (by omega),quotients_row n i hi]
    exact actual_squaring_step n i hi
  · rw [records_row n (n+1) (by omega),powRow_poly,if_neg (by omega)]

theorem record_sharp (n : Nat) :
    (∃ cs rs qs, RecordOK n cs rs qs ∧ cs.length=2^(n+1)) ∧
    (∀ cs rs qs, RecordOK n cs rs qs → 2^(n+1)≤cs.length) :=
  ⟨⟨exactModulusWord n,records n,quotients n,exact_record n,exact_modulus_length n⟩,
    record_degree_lower n⟩

#print axioms record_implies_root
#print axioms record_degree_lower
#print axioms coeffPoly_monomial_word
#print axioms powRow_poly
#print axioms powRow_bound
#print axioms quotientRow_bound
#print axioms actual_squaring_step
#print axioms records_row
#print axioms quotients_row
#print axioms exact_record
#print axioms record_sharp
end
end ATG.FiveSquaringRecord
