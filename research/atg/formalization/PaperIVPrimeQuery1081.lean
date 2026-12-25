import PaperIVPrimeSearch1081
namespace ATG.PaperIVPrimeConstruct1081
open Polynomial ATG.PaperIVFieldCoordinate1080 ATG.PaperIVCoordinate1077

def chooseParams (p : ℕ) : Option (ZMod p × Pair p) := do
  let b ← chooseBase p
  let x ← choosePair b
  pure (b,x)

/-- The field parameters now come from an actual finite residue-pair
algorithm, rather than an unspecified noncomputable choice of a field. -/
theorem chooseParams_correct (p : ℕ) (hp : p.Prime) (hp2 : p≠2) :
    ∃ (b : ZMod p) (x : Pair p),
      chooseParams p=some (b,x) ∧
      Irreducible (X^2-C b : (ZMod p)[X]) ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∀ n, Irreducible (powerBinomial (pairEval b x) n) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb,hi⟩ := chooseBase_correct p hp hp2
  obtain ⟨x,hx,hxi⟩ := choosePair_correct b hi hp2
  exact ⟨b,x,by simp [chooseParams,hb,hx],hi,hxi⟩

/-- A concrete successful parameter search yields the actual field query
with the exact prime residue, not a surrogate ring with unverified modulus. -/
theorem searched_field_query {n m : ℕ} (F : CNF3 n m) (p : ℕ)
    (hp : p.Prime) (hp2 : p≠2)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    ∃ b : ZMod p, ∃ x : Pair p, ∃ hb : Irreducible (X^2-C b : (ZMod p)[X]),
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
      chooseParams p=some (b,x) ∧
      Irreducible (powerBinomial (pairEval b x) (4*(n+m)+1)) ∧
      (baseCoordinate b (fieldCoordinate F (pairEval b x))).val =
        Fintype.card (SatAssignments (clauseTally F)) % p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,x,h,hb,hx⟩ := chooseParams_correct p hp hp2
  letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
  refine ⟨b,x,hb,h,hx _,?_⟩
  rw [fieldCoordinate_correct,baseCoordinate_natCast]
  exact ZMod.val_natCast _ _

noncomputable section
open ATG.PaperIVPrimeSupply1079
/-- The parameter generator is executable; the requested coordinate of
the enormous field element remains the mathematical query. -/
def searchResidue {n m : ℕ} (F : CNF3 n m) (p : ℕ) : ℕ := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    match chooseParams p with
    | none => 0
    | some (b,x) =>
      if hb : Irreducible (X^2-C b : (ZMod p)[X]) then
        letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
        (baseCoordinate b (fieldCoordinate F (pairEval b x))).val
      else 0
  else 0

theorem searchResidue_correct {n m : ℕ} (F : CNF3 n m) (p : ℕ)
    (hp : p.Prime) (hp2 : p≠2)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    searchResidue F p = Fintype.card (SatAssignments (clauseTally F)) % p := by
  obtain ⟨b,x,hb,h,hg,he⟩ := searched_field_query F p hp hp2
  unfold searchResidue
  rw [dif_pos hp,h]
  dsimp only
  rw [dif_pos hb]
  exact he

theorem exact_searched_field_count {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    crtList (oddPrimeList n) (searchResidue F) =
      Fintype.card (SatAssignments (clauseTally F)) := by
  apply crtList_recovers_count n _ (assignment_count_le F)
  intro p hp
  have hm := (oddPrimeList_membership n p).mp hp
  apply searchResidue_correct F p
  · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
  · exact (Finset.mem_erase.mp hm).1
end

#print axioms chooseParams_correct
#print axioms searched_field_query
#print axioms searchResidue_correct
#print axioms exact_searched_field_count
end ATG.PaperIVPrimeConstruct1081
