namespace ROOT2167Bridge
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProofWithIND
open D2106 ROOT2167 ATG.G2036
noncomputable section

theorem kf_unary {n : Nat} (k : Code 1) (x : Term n) :
    ROOT2167Logic.kf k x = unary k x := by
  unfold ROOT2167Logic.kf unary
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j

theorem fixed_idempotence (p k : Code 1) (r : Code 2) :
    Derives [] (.eq (ROOT2167Logic.kf (safeCode p k r)
      (ROOT2167Logic.kf (safeCode p k r) ROOT2167Logic.v0))
      (ROOT2167Logic.kf (safeCode p k r) ROOT2167Logic.v0) : Form 1) := by
  simpa only [kf_unary,ROOT2167Logic.v0,safeT] using safe_idempotent p k r (.var 0 : Term 1)

theorem safe_Dfixed_to_D (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R)) :
    Derives [] (.imp (ROOT2167Logic.Dfixed q (safeCode p k r)) (ROOT2167Logic.D q) : Form 0) :=
  ROOT2167Logic.Dfixed_to_D q (safeCode p k r) E c U R
    (fixed_idempotence p k r) ht

theorem D_to_safe_Dfixed (q : Code 5) (p k : Code 1) (r : Code 2) :
    Derives [] (.imp (ROOT2167Logic.D q) (ROOT2167Logic.Dfixed q (safeCode p k r)) : Form 0) :=
  ROOT2167Logic.D_to_Dfixed q (safeCode p k r)

theorem safe_negative_transfer (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R))
    (hd : Derives [] (.not (ROOT2167Logic.D q) : Form 0)) :
    Derives [] (.not (ROOT2167Logic.Dfixed q (safeCode p k r)) : Form 0) :=
  ROOT2167Logic.negative_fixed_transfer q (safeCode p k r) E c U R
    (fixed_idempotence p k r) ht hd

theorem archived_safe_Dfixed_to_D (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R)) :
    Archived.PrintedProvable (Archived.closeAll
      (.imp (ROOT2167Logic.Dfixed q (safeCode p k r)) (ROOT2167Logic.D q) : Form 0)) :=
  exact_archived_transfer _ (safe_Dfixed_to_D q p k E r c U R ht)

theorem archived_safe_negative_transfer (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R))
    (hd : Derives [] (.not (ROOT2167Logic.D q) : Form 0)) :
    Archived.PrintedProvable (Archived.closeAll
      (.not (ROOT2167Logic.Dfixed q (safeCode p k r)) : Form 0)) :=
  exact_archived_transfer _ (safe_negative_transfer q p k E r c U R ht hd)

-- Compose arbitrary archived proof witnesses by actual finite-context logic;
-- no reverse archive-to-source translation is needed.
theorem archived_mp (a b : Form 0)
    (hi : Archived.PrintedProvable (.imp a b))
    (ha : Archived.PrintedProvable a) : Archived.PrintedProvable b := by
  obtain ⟨Γ,hΓ,di⟩ := hi
  obtain ⟨Δ,hΔ,da⟩ := ha
  refine ⟨Γ++Δ,?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact hΓ q h
    · exact hΔ q h
  · exact ATG.BinaryPVProof.Derives.impE
      (ATG.BinaryPVProof.Derives.weak (fun q h => List.mem_append.mpr (Or.inl h)) di)
      (ATG.BinaryPVProof.Derives.weak (fun q h => List.mem_append.mpr (Or.inr h)) da)

theorem safe_negative_imp (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R)) :
    Derives [] (.imp (.not (ROOT2167Logic.D q))
      (.not (ROOT2167Logic.Dfixed q (safeCode p k r))) : Form 0) := by
  apply Derives.impI
  apply Derives.notI
  exact Derives.notE (Derives.hyp (by simp)) (Derives.impE
    (Derives.weak (by simp) (safe_Dfixed_to_D q p k E r c U R ht))
    (Derives.hyp (by simp)))

theorem archived_arbitrary_negative_transfer (q : Code 5) (p k E : Code 1) (r c U : Code 2) (R : Code 5)
    (ht : Derives [] (ROOT2167Logic.Transport q (safeCode p k r) c E U R))
    (hd : Archived.PrintedProvable (.not (ROOT2167Logic.D q) : Form 0)) :
    Archived.PrintedProvable (.not (ROOT2167Logic.Dfixed q (safeCode p k r)) : Form 0) :=
  archived_mp _ _ (exact_archived_transfer _ (safe_negative_imp q p k E r c U R ht)) hd

#print axioms archived_mp
#print axioms safe_negative_imp
#print axioms archived_arbitrary_negative_transfer

#print axioms fixed_idempotence
#print axioms safe_Dfixed_to_D
#print axioms D_to_safe_Dfixed
#print axioms safe_negative_transfer
#print axioms archived_safe_Dfixed_to_D
#print axioms archived_safe_negative_transfer
end
end ROOT2167Bridge
