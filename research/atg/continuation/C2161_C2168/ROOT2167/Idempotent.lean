namespace ROOT2167
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2154
noncomputable section
set_option maxHeartbeats 6000000

-- Any actual unary formed candidate normalizer k and any actual unary test p.
-- The strict comparator ensures a Boolean test without assuming p Boolean.
def testT {n : Nat} (p : Code 1) (x : Term n) : Term n :=
  lessT C0 (unary p x)

def relT {n : Nat} (r : Code 2) (x y : Term n) : Term n :=
  lessT C0 (binary r x y)

def safeBody {n : Nat} (p k : Code 1) (r : Code 2) (x : Term n) : Term n :=
  chooseT (testT p x) x
    (chooseT (testT p (unary k x))
      (chooseT (relT r x (unary k x)) (unary k x) x) x)

def safeCode (p k : Code 1) (r : Code 2) : Code 1 := .compose (safeBody p k r (.var 0))

def safeT {n : Nat} (p k : Code 1) (r : Code 2) (x : Term n) : Term n := unary (safeCode p k r) x

-- Actual formed term defining axiom, not semantics or an FP oracle.
theorem safe_unfold {n : Nat} (p k : Code 1) (r : Code 2) (x : Term n) :
    Derives [] (.eq (safeT p k r x) (safeBody p k r x)) := by
  let body : Term 1 := safeBody p k r (.var 0)
  let s : Sub 1 n := fun _ => x
  have h := Derives.sub s (Derives.ax (Ax.term body) :
    Derives [] (embedOpen (termAxiom body)))
  have hh : Derives [] (.eq (.app (.compose body) s) (substTerm s body)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using h
  have he : substTerm s body = safeBody p k r x := by
    unfold s body safeBody testT relT chooseT lessT negT mulT addT
    simp only [subst_binary,subst_unary,subst_succT,substTerm,subst_const_zero]
  rw [he] at hh
  exact hh

theorem test_boolean {n : Nat} (p : Code 1) (x : Term n) :
    Derives [] (boolForm (testT p x)) := less_boolean_at C0 (unary p x)

theorem safe_kept {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r : Code 2) (x : Term n)
    (h : Derives Γ (.eq (testT p x) C1)) :
    Derives Γ (.eq (safeT p k r x) x) :=
  eq_trans_obj (weak0 (safe_unfold p k r x))
    (choose_numeric_from true _ _ _ h)

theorem rel_boolean {n : Nat} (r : Code 2) (x y : Term n) :
    Derives [] (boolForm (relT r x y)) := less_boolean_at C0 (binary r x y)

theorem safe_accepted {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r : Code 2) (x : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C1))
    (hr : Derives Γ (.eq (relT r x (unary k x)) C1)) :
    Derives Γ (.eq (safeT p k r x) (unary k x)) :=
  eq_trans_obj (weak0 (safe_unfold p k r x))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0)
      (eq_trans_obj (choose_numeric_from true _ _ _ h1) (choose_numeric_from true _ _ _ hr)))

theorem safe_fallback {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r : Code 2) (x : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C0)) :
    Derives Γ (.eq (safeT p k r x) x) :=
  eq_trans_obj (weak0 (safe_unfold p k r x))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0)
      (choose_numeric_from false _ _ _ h1))

theorem safe_badrel {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r : Code 2) (x : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C1))
    (hr : Derives Γ (.eq (relT r x (unary k x)) C0)) :
    Derives Γ (.eq (safeT p k r x) x) :=
  eq_trans_obj (weak0 (safe_unfold p k r x))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0)
      (eq_trans_obj (choose_numeric_from true _ _ _ h1) (choose_numeric_from false _ _ _ hr)))

theorem safe_image {n : Nat} (p k : Code 1) (r : Code 2) (x : Term n) :
    Derives [] (.or (.eq (safeT p k r x) x)
      (.and (.eq (safeT p k r x) (unary k x))
        (.and (.eq (testT p (unary k x)) C1) (.eq (relT r x (unary k x)) C1)))) := by
  apply Derives.orE (test_boolean p x)
  · let Γ : List (Form n) := [.eq (testT p x) C0]
    have h0 : Derives Γ (.eq (testT p x) C0) := Derives.hyp (by simp [Γ])
    apply Derives.orE (weak0 (test_boolean p (unary k x)))
    · exact Derives.orL (safe_fallback p k r x (wcons _ h0) (Derives.hyp (by simp)))
    · let Δ := .eq (testT p (unary k x)) C1::Γ
      have h1 : Derives Δ (.eq (testT p (unary k x)) C1) := Derives.hyp (by simp [Δ])
      apply Derives.orE (weak0 (rel_boolean r x (unary k x)))
      · exact Derives.orL (safe_badrel p k r x (wcons _ (wcons _ h0)) (wcons _ h1) (Derives.hyp (by simp)))
      · have hr : Derives (.eq (relT r x (unary k x)) C1::Δ) (.eq (relT r x (unary k x)) C1) :=
          Derives.hyp (by simp)
        exact Derives.orR (Derives.andI (safe_accepted p k r x (wcons _ (wcons _ h0)) (wcons _ h1) hr)
          (Derives.andI (wcons _ h1) hr))
  · exact Derives.orL (safe_kept p k r x (Derives.hyp (by simp)))

-- Crucial: no correctness, idempotence or parser property of k or p assumed.
theorem safe_idempotent {n : Nat} (p k : Code 1) (r : Code 2) (x : Term n) :
    Derives [] (.eq (safeT p k r (safeT p k r x)) (safeT p k r x)) := by
  apply Derives.orE (safe_image p k r x)
  · have h : Derives [.eq (safeT p k r x) x] (.eq (safeT p k r x) x) :=
      Derives.hyp (by simp)
    exact unary_congr_obj (safeCode p k r) _ _ h
  · let H : Form n := .and (.eq (safeT p k r x) (unary k x))
        (.and (.eq (testT p (unary k x)) C1) (.eq (relT r x (unary k x)) C1))
    have h : Derives [H] H := Derives.hyp (by simp)
    have hv := Derives.andL h
    have ht := Derives.andL (Derives.andR h)
    exact eq_trans_obj (unary_congr_obj (safeCode p k r) _ _ hv)
      (eq_trans_obj (safe_kept p k r (unary k x) ht) (eq_symm_object hv))

theorem archived_safe_image (p k : Code 1) (r : Code 2) :
    Archived.PrintedProvable
      (Archived.closeAll (.or (.eq (safeT p k r (.var 0 : Term 1)) (.var 0))
        (.and (.eq (safeT p k r (.var 0 : Term 1)) (unary k (.var 0)))
          (.and (.eq (testT p (unary k (.var 0 : Term 1))) C1)
            (.eq (relT r (.var 0 : Term 1) (unary k (.var 0 : Term 1))) C1))))) :=
  exact_archived_transfer _ (safe_image p k r (.var 0))

theorem archived_safe_idempotent (p k : Code 1) (r : Code 2) :
    Archived.PrintedProvable
      (Archived.closeAll (.eq (safeT p k r (safeT p k r (.var 0 : Term 1))) (safeT p k r (.var 0 : Term 1)))) :=
  exact_archived_transfer _ (safe_idempotent p k r (.var 0))

-- Actual total adaptive witness map: identity on either fall-back branch,
-- and given certified map only on the accepted normalization branch.
def mapBody {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) : Term n :=
  chooseT (testT p x) w
    (chooseT (testT p (unary k x))
      (chooseT (relT r x (unary k x)) (binary m x w) w) w)

def mapCode (p k : Code 1) (r m : Code 2) : Code 2 :=
  .compose (mapBody p k r m (.var 0) (.var 1))

def mapT {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) : Term n :=
  binary (mapCode p k r m) x w

theorem map_unfold {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) :
    Derives [] (.eq (mapT p k r m x w) (mapBody p k r m x w)) := by
  let body : Term 2 := mapBody p k r m (.var 0) (.var 1)
  let s : Sub 2 n := Fin.cases x (fun _=>w)
  have h := Derives.sub s (Derives.ax (Ax.term body) :
    Derives [] (embedOpen (termAxiom body)))
  have hh : Derives [] (.eq (.app (.compose body) s) (substTerm s body)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using h
  have he : substTerm s body = mapBody p k r m x w := by
    unfold s body mapBody testT relT chooseT lessT negT mulT addT
    simp only [subst_binary,subst_unary,subst_succT,substTerm,subst_const_zero]
    rfl
  rw [he] at hh
  exact hh

theorem map_kept {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r m : Code 2) (x w : Term n)
    (h : Derives Γ (.eq (testT p x) C1)) :
    Derives Γ (.eq (mapT p k r m x w) w) :=
  eq_trans_obj (weak0 (map_unfold p k r m x w)) (choose_numeric_from true _ _ _ h)

theorem map_accepted {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r m : Code 2) (x w : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C1))
    (hr : Derives Γ (.eq (relT r x (unary k x)) C1)) :
    Derives Γ (.eq (mapT p k r m x w) (binary m x w)) :=
  eq_trans_obj (weak0 (map_unfold p k r m x w))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0)
      (eq_trans_obj (choose_numeric_from true _ _ _ h1) (choose_numeric_from true _ _ _ hr)))

theorem map_fallback {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r m : Code 2) (x w : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C0)) :
    Derives Γ (.eq (mapT p k r m x w) w) :=
  eq_trans_obj (weak0 (map_unfold p k r m x w))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0) (choose_numeric_from false _ _ _ h1))

theorem map_badrel {n : Nat} {Γ : List (Form n)} (p k : Code 1) (r m : Code 2) (x w : Term n)
    (h0 : Derives Γ (.eq (testT p x) C0))
    (h1 : Derives Γ (.eq (testT p (unary k x)) C1))
    (hr : Derives Γ (.eq (relT r x (unary k x)) C0)) :
    Derives Γ (.eq (mapT p k r m x w) w) :=
  eq_trans_obj (weak0 (map_unfold p k r m x w))
    (eq_trans_obj (choose_numeric_from false _ _ _ h0)
      (eq_trans_obj (choose_numeric_from true _ _ _ h1) (choose_numeric_from false _ _ _ hr)))

def keepF {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) : Form n :=
  .and (.eq (safeT p k r x) x) (.eq (mapT p k r m x w) w)
def acceptF {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) : Form n :=
  .and (.eq (safeT p k r x) (unary k x))
    (.and (.eq (mapT p k r m x w) (binary m x w)) (.eq (relT r x (unary k x)) C1))

theorem pair_image {n : Nat} (p k : Code 1) (r m : Code 2) (x w : Term n) :
    Derives [] (.or (keepF p k r m x w) (acceptF p k r m x w)) := by
  apply Derives.orE (test_boolean p x)
  · let Γ : List (Form n) := [.eq (testT p x) C0]
    have h0 : Derives Γ (.eq (testT p x) C0) := Derives.hyp (by simp [Γ])
    apply Derives.orE (weak0 (test_boolean p (unary k x)))
    · have h1 : Derives (.eq (testT p (unary k x)) C0::Γ) (.eq (testT p (unary k x)) C0) :=
        Derives.hyp (by simp)
      exact Derives.orL (Derives.andI (safe_fallback p k r x (wcons _ h0) h1)
        (map_fallback p k r m x w (wcons _ h0) h1))
    · let Δ := .eq (testT p (unary k x)) C1::Γ
      have h1 : Derives Δ (.eq (testT p (unary k x)) C1) := Derives.hyp (by simp [Δ])
      apply Derives.orE (weak0 (rel_boolean r x (unary k x)))
      · have hr : Derives (.eq (relT r x (unary k x)) C0::Δ) (.eq (relT r x (unary k x)) C0) :=
          Derives.hyp (by simp)
        exact Derives.orL (Derives.andI
          (safe_badrel p k r x (wcons _ (wcons _ h0)) (wcons _ h1) hr)
          (map_badrel p k r m x w (wcons _ (wcons _ h0)) (wcons _ h1) hr))
      · have hr : Derives (.eq (relT r x (unary k x)) C1::Δ) (.eq (relT r x (unary k x)) C1) :=
          Derives.hyp (by simp)
        exact Derives.orR (Derives.andI
          (safe_accepted p k r x (wcons _ (wcons _ h0)) (wcons _ h1) hr)
          (Derives.andI (map_accepted p k r m x w (wcons _ (wcons _ h0)) (wcons _ h1) hr) hr))
  · have hx : Derives [.eq (testT p x) C1] (.eq (testT p x) C1) := Derives.hyp (by simp)
    exact Derives.orL (Derives.andI (safe_kept p k r x hx) (map_kept p k r m x w hx))

def valF {n : Nat} (v : Code 2) (x w : Term n) : Form n := .eq (binary v x w) C1

theorem val_congr_to {n : Nat} {Γ : List (Form n)} (v : Code 2) (x x' w w' : Term n)
    (hx : Derives Γ (.eq x x')) (hw : Derives Γ (.eq w w'))
    (hv : Derives Γ (valF v x' w')) : Derives Γ (valF v x w) :=
  eq_trans_obj (binary_congr_left v x x' w hx)
    (eq_trans_obj (binary_congr_right v x' w w' hw) hv)

-- Exact relation-checker soundness and actual Val implementation are proof premises.
theorem forward_safe {n : Nat} {Γ : List (Form n)}
    (p k : Code 1) (r m v : Code 2) (x w : Term n)
    (hv : Derives Γ (valF v x w))
    (sound : Derives Γ (.imp (.and (.eq (relT r x (unary k x)) C1) (valF v x w))
       (valF v (unary k x) (binary m x w)))) :
    Derives Γ (valF v (safeT p k r x) (mapT p k r m x w)) := by
  apply Derives.orE (weak0 (pair_image p k r m x w))
  · have h : Derives (keepF p k r m x w::Γ) (keepF p k r m x w) := Derives.hyp (by simp)
    exact val_congr_to v _ _ _ _ (Derives.andL h) (Derives.andR h) (wcons _ hv)
  · have h : Derives (acceptF p k r m x w::Γ) (acceptF p k r m x w) := Derives.hyp (by simp)
    have vv := Derives.impE (wcons _ sound) (Derives.andI (Derives.andR (Derives.andR h)) (wcons _ hv))
    exact val_congr_to v _ _ _ _ (Derives.andL h) (Derives.andL (Derives.andR h)) vv

theorem backward_safe {n : Nat} {Γ : List (Form n)}
    (p k : Code 1) (r m v : Code 2) (x w : Term n)
    (hv : Derives Γ (valF v (safeT p k r x) w))
    (sound : Derives Γ (.imp (.and (.eq (relT r x (unary k x)) C1) (valF v (unary k x) w))
       (valF v x (binary m x w)))) :
    Derives Γ (valF v x (mapT p k r m x w)) := by
  apply Derives.orE (weak0 (pair_image p k r m x w))
  · have h : Derives (keepF p k r m x w::Γ) (keepF p k r m x w) := Derives.hyp (by simp)
    exact val_congr_to v _ _ _ _ (eq_symm_object (Derives.andL h)) (Derives.andR h) (wcons _ hv)
  · have h : Derives (acceptF p k r m x w::Γ) (acceptF p k r m x w) := Derives.hyp (by simp)
    have vk : Derives (acceptF p k r m x w::Γ) (valF v (unary k x) w) :=
      val_congr_to v _ _ _ _ (eq_symm_object (Derives.andL h)) (Derives.eqRefl _) (wcons _ hv)
    have vv := Derives.impE (wcons _ sound) (Derives.andI (Derives.andR (Derives.andR h)) vk)
    exact val_congr_to v _ _ _ _ (Derives.eqRefl _) (Derives.andL (Derives.andR h)) vv

#print axioms map_unfold
#print axioms map_kept
#print axioms map_accepted
#print axioms map_fallback
#print axioms map_badrel
#print axioms pair_image
#print axioms val_congr_to
#print axioms forward_safe
#print axioms backward_safe

#print axioms safe_unfold
#print axioms test_boolean
#print axioms safe_kept
#print axioms safe_accepted
#print axioms safe_fallback
#print axioms rel_boolean
#print axioms safe_badrel
#print axioms safe_image
#print axioms safe_idempotent
#print axioms archived_safe_image
#print axioms archived_safe_idempotent
end
end ROOT2167
