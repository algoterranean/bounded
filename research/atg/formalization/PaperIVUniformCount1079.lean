import PaperIVCRTRecover1079
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.BigOperators
namespace ATG.PaperIVPrimeSupply1079
open ATG.PaperIVCoordinate1077
open Polynomial
/-! The exact prime sequence and CRT reconstruction of one coefficient
per prime recover the full satisfying assignment count. Bounds below
concern the number and bit length of the CRT moduli and accumulators;
the input residue queries themselves are not asserted to be feasible. -/

theorem bounded_prod {B : ℕ} (l : List ℕ) (h : ∀ p∈l,p≤B) :
    l.prod ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm (B^ps.length) B]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem oddPrimeList_length_le (n : ℕ) : (oddPrimeList n).length ≤ primeBound n+1 := by
  exact (List.length_filter_le _ _).trans (by simp)

theorem oddPrimeList_bound (n p : ℕ) (h : p∈oddPrimeList n) : p ≤ primeBound n := by
  have hm := (oddPrimeList_membership n p).mp h
  have hr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)

theorem product_size_bound (n : ℕ) :
    (oddPrimeList n).prod.size ≤ (primeBound n+1)^2+1 := by
  let B := primeBound n
  have hprod : (oddPrimeList n).prod ≤ B^(B+1) :=
    (bounded_prod _ (fun p h => oddPrimeList_bound n p h)).trans
      (Nat.pow_le_pow_right (by dsimp [B,primeBound]; positivity) (oddPrimeList_length_le n))
  have hB : B ≤ 2^(B+1) := (show B<2^B from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : B^(B+1) ≤ 2^((B+1)^2) := by
    rw [pow_two,pow_mul]
    exact Nat.pow_le_pow_left hB _
  apply Nat.size_le.mpr
  change (oddPrimeList n).prod < 2^((B+1)^2+1)
  have he : (oddPrimeList n).prod ≤ 2^((B+1)^2) := hprod.trans hpow
  exact he.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem crt_output_size_bound (n : ℕ) (r : ℕ→ℕ) :
    (crtList (oddPrimeList n) r).size ≤ (primeBound n+1)^2+1 := by
  have hp : ∀ p∈oddPrimeList n,Nat.Prime p := by
    intro p h
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase
      ((oddPrimeList_membership n p).mp h))).2
  exact (Nat.size_le_size (crtList_spec _ _ (oddPrimeList_nodup n) hp).1.le).trans
    (product_size_bound n)

theorem assignment_count_le {n m : ℕ} (F : CNF3 n m)
    [inst : Fintype (SatAssignments (clauseTally F))] :
    Fintype.card (SatAssignments (clauseTally F)) ≤ 2^n := by
  calc
    _ ≤ Fintype.card (Assign n) := @Fintype.card_le_of_injective (SatAssignments (clauseTally F)) (Assign n) inst _ (fun a => a.val) Subtype.val_injective
    _ = 2^n := by simp [Assign]

/-- Query one actual monic-quotient coefficient. This is a mathematical
query specification, not an efficient algorithm for evaluating the
implicit expression. For a true field presentation in characteristic p
the same coefficient equality holds after base-field extension. -/
noncomputable def quotientResidue {n m : ℕ} (F : CNF3 n m) (p : ℕ) : ℕ :=
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    ((generating (R := ZMod p) (literalWeights F) %ₘ
      (X^(extensionDegree n m) - C (1:ZMod p))).coeff
      (digitCode (targetDigits n m))).val
  else 0

theorem quotientResidue_correct {n m : ℕ} (F : CNF3 n m) (p : ℕ) (hp : p.Prime)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    quotientResidue F p = Fintype.card (SatAssignments (clauseTally F)) % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [quotientResidue,dif_pos hp,cnf_quotient_coefficient F]
  exact ZMod.val_natCast _ _

/-- One modular-coordinate query at each prime in a polynomially bounded
explicit list suffices to reconstruct the entire satisfying-assignment
count by the proved finite CRT routine. -/
theorem exact_uniform_count {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    crtList (oddPrimeList n) (quotientResidue F) =
      Fintype.card (SatAssignments (clauseTally F)) := by
  apply crtList_recovers_count n _ (assignment_count_le F)
  intro p hp
  apply quotientResidue_correct F p
  exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase
    ((oddPrimeList_membership n p).mp hp))).2

#print axioms bounded_prod
#print axioms oddPrimeList_length_le
#print axioms oddPrimeList_bound
#print axioms product_size_bound
#print axioms crt_output_size_bound
#print axioms assignment_count_le
#print axioms quotientResidue_correct
#print axioms exact_uniform_count
end ATG.PaperIVPrimeSupply1079
