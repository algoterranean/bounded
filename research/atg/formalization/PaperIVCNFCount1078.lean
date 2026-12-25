import PaperIVCNFRows1078
namespace ATG.PaperIVCoordinate1077
open scoped BigOperators
/-! Explicit bijection between literal indexed masks of positional item
weights and satisfying assignments, including unique slack selections.
No assumption of distinct numeric weights. -/

def unpackPicks {n m : ℕ} (b : Fin ((n+n)+(m+m)) → Bool) : Picks n × Picks m :=
  (fun i => (b (Fin.castAdd (m+m) (Fin.castAdd n i)),
             b (Fin.castAdd (m+m) (Fin.natAdd n i))),
   fun j => (b (Fin.natAdd (n+n) (Fin.castAdd m j)),
             b (Fin.natAdd (n+n) (Fin.natAdd m j))))

theorem unpack_pack {n m : ℕ} (p : Picks n) (s : Picks m) :
    unpackPicks (pickBits p s) = (p,s) := by
  apply Prod.ext <;> funext i <;> simp only [unpackPicks,pickBits,Fin.addCases_left,Fin.addCases_right,Prod.eta]

theorem pack_unpack {n m : ℕ} (b : Fin ((n+n)+(m+m)) → Bool) :
    pickBits (unpackPicks b).1 (unpackPicks b).2 = b := by
  funext i
  refine Fin.addCases (motive := fun i => pickBits (unpackPicks b).1 (unpackPicks b).2 i = b i) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive := fun i => pickBits (unpackPicks b).1 (unpackPicks b).2 (Fin.castAdd (m+m) i) = b (Fin.castAdd (m+m) i)) ?_ ?_ i
    · intro j
      simp only [unpackPicks,pickBits,Fin.addCases_left,Fin.addCases_right,Prod.eta]
    · intro j
      simp only [unpackPicks,pickBits,Fin.addCases_left,Fin.addCases_right,Prod.eta]
  · intro i
    refine Fin.addCases (motive := fun i => pickBits (unpackPicks b).1 (unpackPicks b).2 (Fin.natAdd (n+n) i) = b (Fin.natAdd (n+n) i)) ?_ ?_ i
    · intro j
      simp only [unpackPicks,pickBits,Fin.addCases_left,Fin.addCases_right,Prod.eta]
    · intro j
      simp only [unpackPicks,pickBits,Fin.addCases_left,Fin.addCases_right,Prod.eta]

def WeightMasks {k l : ℕ} (rows : Fin l → Fin k → ℕ) (target : Fin k → ℕ) :=
  {b : Fin l → Bool // selectedWeight rows b = digitCode target}

/-- Every actual selection of the literal item weights summing to the
decimal target corresponds to a unique satisfying assignment. -/
def cnfMaskEquiv {n m : ℕ} (F : CNF3 n m) :
    SatAssignments (clauseTally F) ≃ WeightMasks (rows F) (targetDigits n m) :=
  (digitChoicesEquiv (clauseTally F) (clauseTally_le F)).trans
  { toFun := fun d => ⟨pickBits d.val.1 d.val.2, (cnfWeight_iff_digits F d.val.1 d.val.2).mpr d.property⟩
    invFun := fun d => ⟨unpackPicks d.val, (cnfWeight_iff_digits F _ _).mp (by rw [pack_unpack]; exact d.property)⟩
    left_inv := fun d => Subtype.ext (unpack_pack d.val.1 d.val.2)
    right_inv := fun d => Subtype.ext (pack_unpack d.val) }

theorem selected_list_weight {l : ℕ} (w : Fin l → ℕ) (b : Fin l → Bool) :
    weightedSum (List.ofFn w) (List.ofFn b) = ∑ i : Fin l, if b i then w i else 0 := by
  induction l with
  | zero => simp [weightedSum]
  | succ l ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    cases h : b 0 <;> simp [weightedSum,ih]

def literalWeights {n m : ℕ} (F : CNF3 n m) : List ℕ :=
  List.ofFn (rowWeight (rows F))

def MaskLists {n m : ℕ} (F : CNF3 n m) :=
  {bs : List Bool // bs ∈ masks (literalWeights F).length ∧
    weightedSum (literalWeights F) bs = digitCode (targetDigits n m)}

def maskListEquiv {n m : ℕ} (F : CNF3 n m) :
    WeightMasks (rows F) (targetDigits n m) ≃ MaskLists F where
  toFun d :=
    ⟨List.ofFn d.val, ⟨(mem_masks_iff _ _).mpr (by simp [literalWeights]),
      by rw [literalWeights, selected_list_weight]; exact d.property⟩⟩
  invFun d :=
    let h : d.val.length = (n+n)+(m+m) := by
      simpa [literalWeights] using (mem_masks_iff _ _).mp d.property.1
    ⟨fun i => d.val.get (Fin.cast h.symm i), by
      have hh : List.ofFn (fun i : Fin ((n+n)+(m+m)) => d.val.get (Fin.cast h.symm i)) = d.val := by
        apply List.ext_get
        · simp [h]
        · intro j h₁ h₂
          simp
      change (∑ i, if d.val.get (Fin.cast h.symm i) then rowWeight (rows F) i else 0) = _
      rw [← selected_list_weight, hh]
      exact d.property.2⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    simp
  right_inv d := by
    apply Subtype.ext
    apply List.ext_get
    · simp [literalWeights, (mem_masks_iff _ _).mp d.property.1]
    · intro j h₁ h₂
      simp

theorem mask_filter_length_eq_card {n m : ℕ} (F : CNF3 n m)
    [Fintype (MaskLists F)] :
    ((masks (literalWeights F).length).filter fun bs =>
       weightedSum (literalWeights F) bs == digitCode (targetDigits n m)).length =
      Fintype.card (MaskLists F) := by
  classical
  let l := (masks (literalWeights F).length).filter fun bs =>
       weightedSum (literalWeights F) bs == digitCode (targetDigits n m)
  have hn : l.Nodup := (masks_nodup _).filter _
  let S := l.toFinset
  have hS : S.card = l.length := List.toFinset_card_of_nodup hn
  have e : (↥S) ≃ MaskLists F :=
    { toFun := fun x => ⟨x.val, by simpa [S,l,List.mem_filter,beq_iff_eq] using x.property⟩
      invFun := fun x => ⟨x.val, by simpa [S,l,List.mem_filter,beq_iff_eq] using x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change l.length = _
  rw [← hS, ← Fintype.card_coe S, Fintype.card_congr e]

theorem coefficient_cnf_count {R : Type*} [CommSemiring R] {n m : ℕ} (F : CNF3 n m)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    (generating (R := R) (literalWeights F)).coeff (digitCode (targetDigits n m)) =
      (Fintype.card (SatAssignments (clauseTally F)) : R) := by
  rw [index_selection_coefficient, mask_filter_length_eq_card, Fintype.card_congr
    ((cnfMaskEquiv F).trans (maskListEquiv F)).symm]

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms cnfMaskEquiv
#print axioms selected_list_weight
#print axioms maskListEquiv
#print axioms mask_filter_length_eq_card
#print axioms coefficient_cnf_count
end ATG.PaperIVCoordinate1077
