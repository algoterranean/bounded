namespace ROOT2175Branch
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2154
open ROOT2167 ROOT2175 ROOT2167Logic
noncomputable section
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
def branchBit {n : Nat} (k : Code 1) (r : Code 2) (f : Term n) :=
  ATG.G2036.eqT (safeT (fixedCode k) k r f) f
def recordBody {n : Nat} (k : Code 1) (r : Code 2) (R0 R1 : Code 5)
    (e u f w z : Term n) :=
  chooseT (branchBit k r f) (rf R0 e u f w z) (rf R1 e u f w z)
def recordCode (k : Code 1) (r : Code 2) (R0 R1 : Code 5) : Code 5 :=
  .compose (recordBody k r R0 R1 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
theorem record_unfold {n : Nat} (k : Code 1) (r : Code 2) (R0 R1 : Code 5)
    (e u f w z : Term n) :
    Derives [] (.eq (rf (recordCode k r R0 R1) e u f w z) (recordBody k r R0 R1 e u f w z)) := by
  let body : Term 5 := recordBody k r R0 R1 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  let s : Sub 5 n := ![e,u,f,w,z]
  have h := Derives.sub s (Derives.ax (Ax.term body) :
    Derives [] (embedOpen (termAxiom body)))
  have hh : Derives [] (.eq (.app (.compose body) s) (substTerm s body)) := by
    simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars] using h
  have he : substTerm s body = recordBody k r R0 R1 e u f w z := by
    unfold s body recordBody branchBit safeT chooseT negT mulT addT ATG.G2036.eqT
    simp only [sr,subst_binary,subst_unary,subst_succT,substTerm,subst_const_zero]
    rfl
  rw [he] at hh
  exact hh

theorem record_keep {n : Nat} {Γ : List (Form n)} (k : Code 1) (r : Code 2) (R0 R1 : Code 5)
    (e u f w z : Term n) (h : Derives Γ (.eq (safeT (fixedCode k) k r f) f)) :
    Derives Γ (.eq (rf (recordCode k r R0 R1) e u f w z) (rf R0 e u f w z)) :=
  eq_trans_obj (weak0 (record_unfold k r R0 R1 e u f w z))
    (choose_numeric_from true _ _ _ (Derives.impE (Derives.andR
      (weak0 (eqCorrect_source (safeT (fixedCode k) k r f) f))) h))

theorem record_change {n : Nat} {Γ : List (Form n)} (k : Code 1) (r : Code 2) (R0 R1 : Code 5)
    (e u f w z : Term n) (h : Derives Γ (.not (.eq (safeT (fixedCode k) k r f) f))) :
    Derives Γ (.eq (rf (recordCode k r R0 R1) e u f w z) (rf R1 e u f w z)) := by
  apply eq_trans_obj (weak0 (record_unfold k r R0 R1 e u f w z))
  apply choose_numeric_from false
  apply Derives.orE (weak0 (eq_boolean_at (safeT (fixedCode k) k r f) f))
  · have hb0 : Derives (.eq (ATG.G2036.eqT (safeT (fixedCode k) k r f) f) C0::Γ)
        (.eq (ATG.G2036.eqT (safeT (fixedCode k) k r f) f) C0) := Derives.hyp (by simp)
    exact hb0
  · have hb : Derives (.eq (branchBit k r f) C1::Γ) (.eq (branchBit k r f) C1) := Derives.hyp (by simp)
    exact Derives.falseE (Derives.notE (wcons _ h) (Derives.impE
      (Derives.andL (weak0 (eqCorrect_source (safeT (fixedCode k) k r f) f))) hb))

theorem q_replace_f {n : Nat} {Γ : List (Form n)} (q : Code 5)
    (e u f f' w z : Term n) (he : Derives Γ (.eq f f')) (hv : Derives Γ (qf q e u f w z)) :
    Derives Γ (qf q e u f' w z) := by
  let P : Form (n+1) := qf q (weaken e) (weaken u) (.var 0) (weaken w) (weaken z)
  have I (x : Term n) : instanceOf P x = qf q e u x w z := by
    simp only [P,instanceOf,sq,subst_weaken_term,substTerm,plug]
    rfl
  rw [←I f']
  apply Derives.eqReplace P f f' he
  rw [I f]; exact hv

theorem q_replace_w {n : Nat} {Γ : List (Form n)} (q : Code 5)
    (e u f w w' z : Term n) (he : Derives Γ (.eq w w')) (hv : Derives Γ (qf q e u f w z)) :
    Derives Γ (qf q e u f w' z) := by
  let P : Form (n+1) := qf q (weaken e) (weaken u) (weaken f) (.var 0) (weaken z)
  have I (x : Term n) : instanceOf P x = qf q e u f x z := by
    simp only [P,instanceOf,sq,subst_weaken_term,substTerm,plug]
    rfl
  rw [←I w']
  apply Derives.eqReplace P w w' he
  rw [I w]; exact hv

theorem q_replace_z {n : Nat} {Γ : List (Form n)} (q : Code 5)
    (e u f w z z' : Term n) (he : Derives Γ (.eq z z')) (hv : Derives Γ (qf q e u f w z)) :
    Derives Γ (qf q e u f w z') := by
  let P : Form (n+1) := qf q (weaken e) (weaken u) (weaken f) (weaken w) (.var 0)
  have I (x : Term n) : instanceOf P x = qf q e u f w x := by
    simp only [P,instanceOf,sq,subst_weaken_term,substTerm,plug]
    rfl
  rw [←I z']
  apply Derives.eqReplace P z z' he
  rw [I z]; exact hv

-- Two genuine branch proof obligations for the same wrapper E,U, with
-- distinct constructed record maps and exact input/witness matching.
theorem assemble_transport (q : Code 5) (k E : Code 1) (r m U : Code 2) (R0 R1 : Code 5)
    (h0 : Derives [] (.imp
      (.and (.eq (safeT (fixedCode k) k r (v2 : Term 5)) v2)
        (qf q v4 v3 v2 v1 v0))
      (qf q (ef E v4) (uf U v4 v3) v2 v1 (rf R0 v4 v3 v2 v1 v0))))
    (h1 : Derives [] (.imp
      (.and (.eq (relT r (v2 : Term 5) (unary k v2)) C1)
        (qf q v4 v3 (unary k v2) (binary m v2 v1) v0))
      (qf q (ef E v4) (uf U v4 v3) v2 v1 (rf R1 v4 v3 v2 v1 v0)))) :
    Derives [] (.imp
      (qf q v4 v3 (safeT (fixedCode k) k r (v2 : Term 5))
        (mapT (fixedCode k) k r m v2 v1) v0)
      (qf q (ef E v4) (uf U v4 v3) v2 v1 (rf (recordCode k r R0 R1) v4 v3 v2 v1 v0))) := by
  apply Derives.impI
  let f : Term 5 := v2
  let w : Term 5 := v1
  let e : Term 5 := v4
  let u : Term 5 := v3
  let z : Term 5 := v0
  let S := safeT (fixedCode k) k r f
  let M := mapT (fixedCode k) k r m f w
  let A := qf q e u S M z
  have ha : Derives [A] A := Derives.hyp (by simp)
  apply Derives.orE (weak0 (em_obj (.eq S f)))
  · let Γ := [.eq S f,A]
    have hf : Derives Γ (.eq S f) := Derives.hyp (by simp [Γ])
    have hw := Derives.impE (weak0 (exact_keep_map k r m f w)) hf
    have hq := q_replace_w q e u f M w z hw (q_replace_f q e u S f M z hf (wcons _ ha))
    have ht := Derives.impE (weak0 h0) (Derives.andI hf hq)
    exact q_replace_z q (ef E e) (uf U e u) f w _ _
      (eq_symm_object (record_keep k r R0 R1 e u f w z hf)) ht
  · let Γ := [.not (.eq S f),A]
    have hf : Derives Γ (.not (.eq S f)) := Derives.hyp (by simp [Γ])
    have hc := Derives.impE (weak0 (changed_certified k r f)) hf
    have hw := Derives.impE (weak0 (exact_changed_map k r m f w)) hf
    have hq := q_replace_w q e u (unary k f) M (binary m f w) z hw
      (q_replace_f q e u S (unary k f) M z (Derives.andL hc) (wcons _ ha))
    have ht := Derives.impE (weak0 h1) (Derives.andI (Derives.andR (Derives.andR hc)) hq)
    exact q_replace_z q (ef E e) (uf U e u) f w _ _
      (eq_symm_object (record_change k r R0 R1 e u f w z hf)) ht
-- The exact actual ROOT2167Logic.Transport formula, not a parallel
-- logical statement whose Code arguments might silently differ.
theorem kf_literal {n : Nat} (k : Code 1) (x : Term n) :
    kf k x = unary k x := by
  unfold kf unary
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j
theorem cf_literal {n : Nat} (k : Code 2) (x w : Term n) :
    cf k x w = binary k x w := by
  unfold cf binary
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j

theorem assemble_exact_transport (q : Code 5) (k E : Code 1) (r m U : Code 2) (R0 R1 : Code 5)
    (h0 : Derives [] (.imp
      (.and (.eq (safeT (fixedCode k) k r (v2 : Term 5)) v2)
        (qf q v4 v3 v2 v1 v0))
      (qf q (ef E v4) (uf U v4 v3) v2 v1 (rf R0 v4 v3 v2 v1 v0))))
    (h1 : Derives [] (.imp
      (.and (.eq (relT r (v2 : Term 5) (unary k v2)) C1)
        (qf q v4 v3 (unary k v2) (binary m v2 v1) v0))
      (qf q (ef E v4) (uf U v4 v3) v2 v1 (rf R1 v4 v3 v2 v1 v0)))) :
    Derives [] (Transport q (safeCode (fixedCode k) k r) (mapCode (fixedCode k) k r m) E U
      (recordCode k r R0 R1)) := by
  simpa only [Transport,kf_literal,cf_literal,safeT,mapT] using assemble_transport q k E r m U R0 R1 h0 h1

#print axioms kf_literal
#print axioms cf_literal
#print axioms assemble_exact_transport
#print axioms record_unfold
#print axioms record_keep
#print axioms record_change
#print axioms q_replace_f
#print axioms q_replace_w
#print axioms q_replace_z
#print axioms assemble_transport
end
end ROOT2175Branch
