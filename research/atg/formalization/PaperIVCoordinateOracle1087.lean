import PaperIVCoordinateResources1087
import PaperIVCoordinateField1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVPrimeSupply1079

/-- Exact list of oracle requests, represented as a prime and a common
binary coordinate descriptor. The field parameters for each odd prime
are supplied by chooseParams, independently of the unknown count. -/
def requestList (xs : List Bool) : List (Nat × List Bool) :=
  match sourceDecode xs with
  | none => []
  | some ⟨n,_,_⟩ => (oddPrimeList n).map fun p => (p,reduction xs)

def oracleRecover (R : Nat → List Bool → Nat) (xs : List Bool) : Nat :=
  match sourceDecode xs with
  | none => 0
  | some ⟨n,_,_⟩ => crtList (oddPrimeList n) (fun p => R p (reduction xs))

theorem requestList_count (xs : List Bool) :
    (requestList xs).length ≤ primeBound xs.length+1 := by
  cases h : sourceDecode xs with
  | none => simp [requestList,h]
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    have hn := sourceDecode_size _ _ _ _ h
    have hl : n≤xs.length := by omega
    have hp := Nat.pow_le_pow_left (show n+2≤xs.length+2 by omega) 2
    simp only [requestList,h,List.length_map,oddPrimeList]
    have hf := List.length_filter_le (fun p : Nat => decide (p.Prime∧p≠2))
      (List.range (primeBound n+1))
    rw [List.length_range] at hf
    unfold primeBound at *
    omega

theorem requestList_prime_bound (xs : List Bool) (p : Nat) (ys : List Bool)
    (hreq : (p,ys)∈requestList xs) :
    p.Prime ∧ p≠2 ∧ p≤primeBound xs.length ∧ ys=reduction xs := by
  cases h : sourceDecode xs with
  | none => simp [requestList,h] at hreq
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    have hn := sourceDecode_size _ _ _ _ h
    simp [requestList,h,oddPrimeList,List.mem_filter] at hreq
    obtain ⟨j,⟨hj,hp,hne⟩,rfl,rfl⟩ := hreq
    have hpw := Nat.pow_le_pow_left (show n+2≤xs.length+2 by omega) 2
    unfold primeBound at *
    exact ⟨j.2.1,j.2.2,by omega,rfl⟩

/-- A finite oracle computation returns the exact satisfying count if
each actually requested field residue equals the specified residue.
The hypothesis is discharged mathematically by odd_actual_query; it
does not suppose an efficient implementation of the coordinate oracle. -/
theorem oracleRecover_correct (R : Nat → List Bool → Nat) (xs : List Bool)
    (hR : ∀ p ys,(p,ys)∈requestList xs → R p ys=acceptedCount 2 ys%p) :
    oracleRecover R xs=sourceCount xs := by
  cases h : sourceDecode xs with
  | none => simp [oracleRecover,sourceCount,h]
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    letI : Fintype (SatAssignments (clauseTally F)) := by
      unfold SatAssignments
      exact Fintype.ofFinite _
    letI : Fintype (MaskLists F) :=
      Fintype.ofEquiv _ ((cnfMaskEquiv F).trans (maskListEquiv F))
    unfold oracleRecover sourceCount
    rw [h]
    change crtList (oddPrimeList n) (fun p => R p (reduction xs))=
      Nat.card (SatAssignments (clauseTally F))
    apply crtList_recovers_count n
    · rw [Nat.card_eq_fintype_card]
      exact assignment_count_le F
    · intro p hp
      have hr : (p,reduction xs)∈requestList xs := by simp [requestList,h,hp]
      rw [hR _ _ hr,reduction_count_all xs 2 (by decide)]
      simp [sourceCount,h]

#print axioms requestList_count
#print axioms requestList_prime_bound
#print axioms oracleRecover_correct
end ATG.PaperIVCoordinate1087
