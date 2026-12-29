namespace ROOT2175
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2154 ROOT2167
noncomputable section
set_option maxHeartbeats 6000000

-- The recognizer itself is generated from k, not separately trusted.
def fixedBody {n : Nat} (k : Code 1) (x : Term n) : Term n :=
  ATG.G2036.eqT (unary k x) x
def fixedCode (k : Code 1) : Code 1 := .compose (fixedBody k (.var 0))
theorem fixed_unfold {n : Nat} (k : Code 1) (x : Term n) :
    Derives [] (.eq (unary (fixedCode k) x) (fixedBody k x)) := by
  let body : Term 1 := fixedBody k (.var 0)
  let s : Sub 1 n := fun _ => x
  have h := Derives.sub s (Derives.ax (Ax.term body) :
    Derives [] (embedOpen (termAxiom body)))
  have hh : Derives [] (.eq (.app (.compose body) s) (substTerm s body)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using h
  have he : substTerm s body = fixedBody k x := by
    unfold s body fixedBody ATG.G2036.eqT
    simp only [subst_binary,subst_unary,substTerm]
  rw [he] at hh
  exact hh

theorem less01 {n : Nat} : Derives [] (.eq (lessT (C0:Term n) C1) C1) := by
  apply Derives.impE (Derives.andR (lessCorrect_source C0 C1))
  apply Derives.andI (zero_le_term C1)
  apply Derives.notI
  exact zero_one_false (Derives.hyp (by simp))

theorem positive_bit {n : Nat} (a : Term n) (h : Derives [] (boolForm a)) :
    Derives [] (.eq (lessT C0 a) a) := by
  apply Derives.orE h
  · have he : Derives [.eq a C0] (.eq a C0) := Derives.hyp (by simp)
    exact eq_trans_obj (binary_congr_right lessCode C0 a C0 he)
      (eq_trans_obj (less_zero_of_reverse C0 C0 (weak0 (refl_source C0))) (eq_symm_object he))
  · have he : Derives [.eq a C1] (.eq a C1) := Derives.hyp (by simp)
    exact eq_trans_obj (binary_congr_right lessCode C0 a C1 he)
      (eq_trans_obj (weak0 less01) (eq_symm_object he))

theorem fixed_test_exact {n : Nat} (k : Code 1) (x : Term n) :
    Derives [] (.eq (testT (fixedCode k) x) (fixedBody k x)) := by
  unfold testT
  exact eq_trans_obj (binary_congr_right lessCode C0 _ _ (fixed_unfold k x))
    (positive_bit _ (eq_boolean_at _ _))

theorem fixed_test_iff {n : Nat} (k : Code 1) (x : Term n) :
    Derives [] (.and
      (.imp (.eq (testT (fixedCode k) x) C1) (.eq (unary k x) x))
      (.imp (.eq (unary k x) x) (.eq (testT (fixedCode k) x) C1))) := by
  apply Derives.andI
  · apply Derives.impI
    have h : Derives [.eq (testT (fixedCode k) x) C1]
        (.eq (testT (fixedCode k) x) C1) := Derives.hyp (by simp)
    exact Derives.impE (Derives.andL (weak0 (eqCorrect_source (unary k x) x)))
      (eq_trans_obj (eq_symm_object (weak0 (fixed_test_exact k x))) h)
  · apply Derives.impI
    exact eq_trans_obj (weak0 (fixed_test_exact k x))
      (Derives.impE (Derives.andR (weak0 (eqCorrect_source (unary k x) x))) (Derives.hyp (by simp)))

-- No hypothesis that k is idempotent everywhere. Local retraction and
-- receipt success suffice to recover the original candidate at this input.
theorem local_candidate {n : Nat} (k : Code 1) (r : Code 2) (x : Term n) :
    Derives [] (.imp (.and (.eq (unary k (unary k x)) (unary k x))
       (.eq (relT r x (unary k x)) C1))
       (.eq (safeT (fixedCode k) k r x) (unary k x))) := by
  apply Derives.impI
  let A : Form n := .and (.eq (unary k (unary k x)) (unary k x))
       (.eq (relT r x (unary k x)) C1)
  have ha : Derives [A] A := Derives.hyp (by simp)
  have ht := Derives.impE (Derives.andR (weak0 (fixed_test_iff k (unary k x)))) (Derives.andL ha)
  apply Derives.orE (weak0 (test_boolean (fixedCode k) x))
  · exact safe_accepted (fixedCode k) k r x (Derives.hyp (by simp)) (wcons _ ht)
      (wcons _ (Derives.andR ha))
  · have h : Derives [.eq (testT (fixedCode k) x) C1,A]
        (.eq (testT (fixedCode k) x) C1) := Derives.hyp (by simp)
    exact eq_trans_obj (safe_kept (fixedCode k) k r x h)
      (eq_symm_object (Derives.impE (Derives.andL (weak0 (fixed_test_iff k x))) h))

-- A changed raw certifies actual primitive fixedness of its image.
theorem changed_certified {n : Nat} (k : Code 1) (r : Code 2) (x : Term n) :
    Derives [] (.imp (.not (.eq (safeT (fixedCode k) k r x) x))
      (.and (.eq (safeT (fixedCode k) k r x) (unary k x))
        (.and (.eq (unary k (unary k x)) (unary k x))
          (.eq (relT r x (unary k x)) C1)))) := by
  apply Derives.impI
  let A : Form n := .not (.eq (safeT (fixedCode k) k r x) x)
  have hn : Derives [A] A := Derives.hyp (by simp)
  apply Derives.orE (weak0 (safe_image (fixedCode k) k r x))
  · exact Derives.falseE (Derives.notE (wcons _ hn) (Derives.hyp (by simp)))
  · let H : Form n := .and (.eq (safeT (fixedCode k) k r x) (unary k x))
          (.and (.eq (testT (fixedCode k) (unary k x)) C1)
             (.eq (relT r x (unary k x)) C1))
    have h : Derives [H,A] H := Derives.hyp (by simp)
    exact Derives.andI (Derives.andL h) (Derives.andI
      (Derives.impE (Derives.andL (weak0 (fixed_test_iff k (unary k x))))
        (Derives.andL (Derives.andR h))) (Derives.andR (Derives.andR h)))

theorem archived_recognizer (k : Code 1) : Archived.PrintedProvable
    (Archived.closeAll (.and
      (.imp (.eq (testT (fixedCode k) (.var 0 : Term 1)) C1) (.eq (unary k (.var 0 : Term 1)) (.var 0)))
      (.imp (.eq (unary k (.var 0 : Term 1)) (.var 0)) (.eq (testT (fixedCode k) (.var 0 : Term 1)) C1)))) :=
  exact_archived_transfer _ (fixed_test_iff k (.var 0 : Term 1))
theorem archived_local_candidate (k : Code 1) (r : Code 2) : Archived.PrintedProvable
    (Archived.closeAll (.imp (.and (.eq (unary k (unary k (.var 0 : Term 1))) (unary k (.var 0 : Term 1)))
       (.eq (relT r (.var 0 : Term 1) (unary k (.var 0 : Term 1))) C1))
       (.eq (safeT (fixedCode k) k r (.var 0 : Term 1)) (unary k (.var 0 : Term 1))))) :=
  exact_archived_transfer _ (local_candidate k r (.var 0 : Term 1))

-- If the generated retraction keeps the raw, an arbitrary candidate
-- witness (or auxiliary) transformer is not allowed to change it.
-- The equality-generated test removes the ambiguous k(x)=x accepted case.
theorem exact_keep_map {n : Nat} (k : Code 1) (r m : Code 2) (x w : Term n) :
    Derives [] (.imp (.eq (safeT (fixedCode k) k r x) x)
      (.eq (mapT (fixedCode k) k r m x w) w)) := by
  apply Derives.impI
  let A : Form n := .eq (safeT (fixedCode k) k r x) x
  have ha : Derives [A] A := Derives.hyp (by simp)
  apply Derives.orE (weak0 (test_boolean (fixedCode k) x))
  · let B : Form n := .eq (testT (fixedCode k) x) C0
    let Γ := [B,A]
    have hb : Derives Γ B := Derives.hyp (by simp [Γ])
    apply Derives.orE (weak0 (test_boolean (fixedCode k) (unary k x)))
    · exact map_fallback (fixedCode k) k r m x w (wcons _ hb) (Derives.hyp (by simp))
    · let C : Form n := .eq (testT (fixedCode k) (unary k x)) C1
      have hc : Derives (C::Γ) C := Derives.hyp (by simp)
      apply Derives.orE (weak0 (rel_boolean r x (unary k x)))
      · exact map_badrel (fixedCode k) k r m x w (wcons _ (wcons _ hb))
          (wcons _ hc) (Derives.hyp (by simp))
      · have hr : Derives (.eq (relT r x (unary k x)) C1::C::Γ)
          (.eq (relT r x (unary k x)) C1) := Derives.hyp (by simp)
        have hk := safe_accepted (fixedCode k) k r x (wcons _ (wcons _ hb)) (wcons _ hc) hr
        have hx := eq_trans_obj (eq_symm_object hk) (wcons _ (wcons _ (wcons _ ha)))
        have ht := Derives.impE (Derives.andR (weak0 (fixed_test_iff k x))) hx
        exact Derives.falseE (zero_one_false (eq_trans_obj
          (eq_symm_object (wcons _ (wcons _ hb))) ht))
  · exact map_kept (fixedCode k) k r m x w (Derives.hyp (by simp))

theorem exact_changed_map {n : Nat} (k : Code 1) (r m : Code 2) (x w : Term n) :
    Derives [] (.imp (.not (.eq (safeT (fixedCode k) k r x) x))
      (.eq (mapT (fixedCode k) k r m x w) (binary m x w))) := by
  apply Derives.impI
  let A : Form n := .not (.eq (safeT (fixedCode k) k r x) x)
  have hn : Derives [A] A := Derives.hyp (by simp)
  apply Derives.orE (weak0 (pair_image (fixedCode k) k r m x w))
  · have h : Derives [keepF (fixedCode k) k r m x w,A] (keepF (fixedCode k) k r m x w) :=
      Derives.hyp (by simp)
    exact Derives.falseE (Derives.notE (wcons _ hn) (Derives.andL h))
  · have h : Derives [acceptF (fixedCode k) k r m x w,A] (acceptF (fixedCode k) k r m x w) :=
      Derives.hyp (by simp)
    exact Derives.andL (Derives.andR h)

theorem archived_exact_keep_map (k : Code 1) (r m : Code 2) : Archived.PrintedProvable
    (Archived.closeAll (.imp (.eq (safeT (fixedCode k) k r (.var 0 : Term 2)) (.var 0))
      (.eq (mapT (fixedCode k) k r m (.var 0 : Term 2) (.var 1)) (.var 1)))) :=
  exact_archived_transfer _ (exact_keep_map k r m (.var 0 : Term 2) (.var 1))
theorem archived_exact_changed_map (k : Code 1) (r m : Code 2) : Archived.PrintedProvable
    (Archived.closeAll (.imp (.not (.eq (safeT (fixedCode k) k r (.var 0 : Term 2)) (.var 0)))
      (.eq (mapT (fixedCode k) k r m (.var 0 : Term 2) (.var 1)) (binary m (.var 0 : Term 2) (.var 1))))) :=
  exact_archived_transfer _ (exact_changed_map k r m (.var 0 : Term 2) (.var 1))

#print axioms exact_keep_map
#print axioms exact_changed_map
#print axioms archived_exact_keep_map
#print axioms archived_exact_changed_map
#print axioms fixed_unfold
#print axioms less01
#print axioms positive_bit
#print axioms fixed_test_exact
#print axioms fixed_test_iff
#print axioms local_candidate
#print axioms changed_certified
#print axioms archived_recognizer
#print axioms archived_local_candidate
end
end ROOT2175
