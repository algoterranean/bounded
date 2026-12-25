import PaperIVFieldCoordinate1080
namespace ATG.PaperIVFieldCoordinate1080
open Polynomial ATG.PaperIVCoordinate1077 ATG.PaperIVPrimeSupply1079
noncomputable section

theorem binomial_monic {K : Type*} [Ring K] (a : K) (d : ℕ) :
    (powerBinomial a d).Monic := monic_X_pow_sub_C _ (by positivity)

def quadraticMonic {K : Type*} [Ring K] (b : K) :
    (X^2-C b : K[X]).Monic := monic_X_pow_sub_C _ (by decide)

/-- Extract a coordinate of the *actual quotient-field element*, rather
than a formal promise that a coefficient oracle is correct. Its canonical
normal form is the monic representative uniquely determined by the class. -/
def fieldCoordinate {K : Type*} [Field K] {n m : ℕ}
    (F : CNF3 n m) (a : K) : K :=
  let g := powerBinomial a (4*(n+m)+1)
  ((AdjoinRoot.modByMonicHom (binomial_monic a (4*(n+m)+1)))
    (AdjoinRoot.mk g (generating (R := K) (literalWeights F)))).coeff
    (digitCode (targetDigits n m))

theorem fieldCoordinate_correct {K : Type*} [Field K] {n m : ℕ}
    (F : CNF3 n m) (a : K)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    fieldCoordinate F a = (Fintype.card (SatAssignments (clauseTally F)) : K) := by
  dsimp only [fieldCoordinate]
  rw [AdjoinRoot.modByMonicHom_mk]
  exact cnf_quotient_coefficient F a

/-- The constant coefficient of the quadratic base-field representative
decodes the residue in the original prime field. -/
def baseCoordinate {p : ℕ} (b : ZMod p)
    (x : AdjoinRoot (X^2-C b : (ZMod p)[X])) : ZMod p :=
  ((AdjoinRoot.modByMonicHom (quadraticMonic b)) x).coeff 0

theorem baseCoordinate_natCast {p : ℕ} [Fact p.Prime] (b : ZMod p) (v : ℕ) :
    baseCoordinate b (v : AdjoinRoot (X^2-C b : (ZMod p)[X])) = (v : ZMod p) := by
  let f : (ZMod p)[X] := X^2-C b
  have hc : (v : AdjoinRoot f) = AdjoinRoot.mk f (C (v : ZMod p)) := by
    rw [AdjoinRoot.mk_C]
    exact (map_natCast (AdjoinRoot.of f) v).symm
  have hd : (C (v:ZMod p)).degree < f.degree := by
    apply lt_of_le_of_lt degree_C_le
    rw [(degree_eq_iff_natDegree_eq_of_pos (by decide : 0<2)).mpr
      (show f.natDegree=2 from natDegree_X_pow_sub_C)]
    norm_num
  unfold baseCoordinate
  rw [hc, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (quadraticMonic b)).mpr hd]
  simp

/-- For each odd prime an actual irreducible two-stage field presentation
exists in which the decoded coordinate is exactly the assignment residue. -/
theorem exists_field_query {n m : ℕ} (F : CNF3 n m) (p : ℕ)
    (hp : p.Prime) (hp2 : p≠2)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    ∃ b : ZMod p, ∃ hb : Irreducible (X^2-C b : (ZMod p)[X]),
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
      ∃ a : AdjoinRoot (X^2-C b : (ZMod p)[X]),
        Irreducible (powerBinomial a (4*(n+m)+1)) ∧
        (baseCoordinate b (fieldCoordinate F a)).val =
          Fintype.card (SatAssignments (clauseTally F)) % p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb,a,ha⟩ := oddPrime_field_binomial p hp hp2
  letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
  refine ⟨b,hb,a,ha _,?_⟩
  rw [fieldCoordinate_correct,baseCoordinate_natCast]
  exact ZMod.val_natCast _ _

/-- Base polynomial and coefficient depend only on the prime, not the CNF
or its unknown satisfying count. -/
def primeBase (p : ℕ) (hp : p.Prime) (hp2 : p≠2) : ZMod p :=
  Classical.choose (oddPrime_field_binomial p hp hp2)

theorem primeBase_irreducible (p : ℕ) (hp : p.Prime) (hp2 : p≠2) :
    Irreducible (X^2-C (primeBase p hp hp2) : (ZMod p)[X]) :=
  Classical.choose (Classical.choose_spec (oddPrime_field_binomial p hp hp2))

def primeCoefficient (p : ℕ) (hp : p.Prime) (hp2 : p≠2) :
    AdjoinRoot (X^2-C (primeBase p hp hp2) : (ZMod p)[X]) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible (X^2-C (primeBase p hp hp2) : (ZMod p)[X])) :=
    ⟨primeBase_irreducible p hp hp2⟩
  exact Classical.choose (Classical.choose_spec
    (Classical.choose_spec (oddPrime_field_binomial p hp hp2)))

theorem primeCoefficient_irreducible (p d : ℕ) (hp : p.Prime) (hp2 : p≠2) :
    Irreducible (powerBinomial (primeCoefficient p hp hp2) d) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible (X^2-C (primeBase p hp hp2) : (ZMod p)[X])) :=
    ⟨primeBase_irreducible p hp hp2⟩
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (oddPrime_field_binomial p hp hp2))) d

/-- Query genuine fields at every odd prime. The construction of field
parameters is independent of the input SAT count; no efficient evaluation
of the huge, implicitly represented field element is asserted. -/
def trueFieldResidue {n m : ℕ} (F : CNF3 n m) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    if hp2 : p≠2 then
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C (primeBase p hp hp2) : (ZMod p)[X])) :=
        ⟨primeBase_irreducible p hp hp2⟩
      (baseCoordinate (primeBase p hp hp2)
        (fieldCoordinate F (primeCoefficient p hp hp2))).val
    else 0
  else 0

theorem trueFieldResidue_correct {n m : ℕ} (F : CNF3 n m) (p : ℕ)
    (hp : p.Prime) (hp2 : p≠2)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    trueFieldResidue F p = Fintype.card (SatAssignments (clauseTally F)) % p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible (X^2-C (primeBase p hp hp2) : (ZMod p)[X])) :=
    ⟨primeBase_irreducible p hp hp2⟩
  rw [trueFieldResidue,dif_pos hp,dif_pos hp2,fieldCoordinate_correct,baseCoordinate_natCast]
  exact ZMod.val_natCast _ _

theorem exact_true_field_count {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    crtList (oddPrimeList n) (trueFieldResidue F) =
      Fintype.card (SatAssignments (clauseTally F)) := by
  apply crtList_recovers_count n _ (assignment_count_le F)
  intro p hp
  have hm := (oddPrimeList_membership n p).mp hp
  apply trueFieldResidue_correct F p
  · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
  · exact (Finset.mem_erase.mp hm).1

#print axioms binomial_monic
#print axioms fieldCoordinate_correct
#print axioms baseCoordinate_natCast
#print axioms exists_field_query
#print axioms primeBase_irreducible
#print axioms primeCoefficient_irreducible
#print axioms trueFieldResidue_correct
#print axioms exact_true_field_count
end
end ATG.PaperIVFieldCoordinate1080
