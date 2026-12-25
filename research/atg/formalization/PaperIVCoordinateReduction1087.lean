import PaperIVCoordinateCNFInput1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

theorem sourceDecode_size (xs : List Bool) (n m : Nat) (F : CNF3 n m)
    (h : sourceDecode xs=some ⟨n,m,F⟩) : n+m≤xs.length := by
  unfold sourceDecode at h
  cases hn : readUnary xs with
  | none => simp [hn] at h
  | some er =>
    rcases er with ⟨N,x⟩
    cases hm : readUnary x with
    | none => simp [hn,hm] at h
    | some mr =>
      rcases mr with ⟨M,y⟩
      cases hr : readWords (2*N+1) (M*3) y with
      | none => simp [hn,hm,hr] at h
      | some l =>
        by_cases hv : l.length=M*3 ∧ ∀ x∈l,x<2*N
        · simp [hn,hm,hr,hv] at h
          have hn' : N=n := h.1
          subst N
          have hm' : M=m := by
            obtain ⟨_,he⟩ := h.2
            exact congrArg Sigma.fst (eq_of_heq he)
          subst M
          rw [readUnary_sound _ _ _ hn,readUnary_sound _ _ _ hm]
          simp only [List.length_append,unary_length]
          omega
        · simp [hn,hm,hr,hv] at h

theorem reduction_bound_all (xs : List Bool) :
    (reduction xs).length≤8*xs.length^2+16*xs.length+6 := by
  cases h : sourceDecode xs with
  | none => simp [reduction,h]
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    rw [reduction,h]
    change (cnfBits F).length≤_
    rw [cnfBits_length]
    have hN := sourceDecode_size _ _ _ _ h
    have hp := Nat.pow_le_pow_left hN 2
    omega

noncomputable def sourceCount (xs : List Bool) : Nat :=
  match sourceDecode xs with
  | none => 0
  | some ⟨_,_,F⟩ => Nat.card (SatAssignments (clauseTally F))

/-- Equality of actual branch count on every binary source input, not just
on well-formed formula serializations. No oracle or count is used by reduction. -/
theorem reduction_count_all (xs : List Bool) (d : Nat) (hd : 2≤d) :
    acceptedCount d (reduction xs)=sourceCount xs := by
  unfold sourceCount
  cases h : sourceDecode xs with
  | none => simp [reduction,h,acceptedCount,decode,readUnary]
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    rw [reduction,h]
    change acceptedCount d (cnfBits F)=Nat.card (SatAssignments (clauseTally F))
    letI : Fintype (SatAssignments (clauseTally F)) := by
      unfold SatAssignments
      exact Fintype.ofFinite _
    letI : Fintype (MaskLists F) :=
      Fintype.ofEquiv _ ((cnfMaskEquiv F).trans (maskListEquiv F))
    rw [cnf_accepted_count F d hd,Nat.card_eq_fintype_card]

theorem reduction_mod_all (xs : List Bool) (p d : Nat) (hd : 2≤d) :
    modAccept p d (reduction xs)=true ↔ sourceCount xs%p≠0 := by
  simp [modAccept,reduction_count_all xs d hd]

#print axioms sourceDecode_size
#print axioms reduction_bound_all
#print axioms reduction_count_all
#print axioms reduction_mod_all
end ATG.PaperIVCoordinate1087
