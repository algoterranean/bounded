namespace D2138
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130
noncomputable section
set_option maxHeartbeats 6000000

-- Exact forward step for the helper conjunction scanner, dual to D2130's
-- established backward extraction, not merely standard evaluator truth.
theorem flagAdvance4 (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [] (.imp (.and (.not (.eq (.var 0) C0))
      (subst (changeFirst (ms (.var 0) one)) (flagDesc f)))
      (.eq (appY (flagScan f) (.var 0)) C1)) := by
  let q : Term 4 := .var 0
  let p := ms q one
  let even := mul two p
  let odd := succ even
  let head : Form 4 := .and (.not (.eq q C0)) (subst (changeFirst p) (flagDesc f))
  let Γ : List (Form 4) := [head]
  have he : subst (changeFirst p) (flagDesc f) =
      .and (.eq (appY (flagScan f) p) C1) (.eq (appY f (lenT p)) C1) := by
    unfold flagDesc
    simp only [subst,subst_appY_first,subst_const_one,subst_lenT,substTerm,changeFirst]
    rfl
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have hd := Derives.andR h
  rw [he] at hd
  have hm := mul_one_intro _ _ (Derives.andL hd) (Derives.andR hd)
  have hstep : Derives Γ (.eq (appStep (flagStep f) (appY (flagScan f) p) p) C1) :=
    eq_trans_obj (weak0 (flagStep_matrix f (appY (flagScan f) p) p)) hm
  have hp : Derives [] (.or (.eq q even) (.eq q odd)) := by
    simpa only [msT_eq,mulT_eq] using parity_obj q
  have hE := Derives.sub (changeFirst p) (exact_even_rec (flagStep f) (flag_step_boolean f hf))
  have hE' : Derives [] (.imp (.not (.eq p z))
      (.eq (appY (flagScan f) even) (appStep (flagStep f) (appY (flagScan f) p) p))) := by
    simpa only [flagScan,List.map_nil,subst,subst_appY_first,subst_appStep_first,subst_mul_hist,
      subst_two_hist,subst_zero_hist,substTerm,changeFirst,even] using hE
  have hO := Derives.sub (changeFirst p) (exact_odd_rec (flagStep f) (flag_step_boolean f hf))
  have hsucc (a : Term 4) : substTerm (changeFirst p) (succ a) = succ (substTerm (changeFirst p) a) := rfl
  have hO' : Derives [] (.eq (appY (flagScan f) odd) (appStep (flagStep f) (appY (flagScan f) p) p)) := by
    simpa only [flagScan,List.map_nil,subst,subst_appY_first,subst_appStep_first,subst_mul_hist,
      subst_two_hist,hsucc,substTerm,changeFirst,odd,even] using hO
  apply Derives.impI
  apply Derives.orE (weak0 hp)
  · let Δ : List (Form 4) := .eq q even::Γ
    have hy : Derives Δ (.eq q even) := Derives.hyp (by simp [Δ])
    have hn : Derives Δ (.not (.eq p z)) := by
      apply Derives.notI
      let E := (.eq p z)::Δ
      have ht : Derives E (.eq p z) := Derives.hyp (by simp [E])
      have h2 : Derives E (.eq (mulT C2 p) (mulT C2 C0)) := binary_congr_right .mul _ _ _ ht
      have h3 : Derives E (.eq even (mul two z)) := by simpa only [mulT_eq] using h2
      have h4 : Derives E (.eq (mul two z) z) := by
        simpa only [mulT_eq] using (weak0 (mul_zero_obj (C2 : Term 4)) : Derives E (.eq (mulT C2 C0) C0))
      exact Derives.notE (wcons _ (wcons _ (Derives.andL h))) (eq_trans_obj (wcons _ hy) (eq_trans_obj h3 h4))
    exact eq_trans_obj (appY_congr (flagScan f) q even hy)
      (eq_trans_obj (Derives.impE (weak0 hE') hn) (wcons _ hstep))
  · let Δ : List (Form 4) := .eq q odd::Γ
    have hy : Derives Δ (.eq q odd) := Derives.hyp (by simp [Δ])
    exact eq_trans_obj (appY_congr (flagScan f) q odd hy) (eq_trans_obj (weak0 hO') (wcons _ hstep))

def app4Sub {n : Nat} (q w pack a : Term n) : Sub 4 n :=
  Fin.cases q (Fin.cases w (Fin.cases pack (fun _ => a)))

theorem subst_appY4 {n : Nat} (q w pack a : Term n) (g : Code 4) (t : Term 4) :
    substTerm (app4Sub q w pack a) (appY g t) =
      quaternary g (substTerm (app4Sub q w pack a) t) w pack a := by
  unfold appY quaternary
  change Term.app g _ = Term.app g _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases <;> rfl

def flagAt {n : Nat} (f : Code 4) (i w pack a : Term n) : Term n :=
  quaternary f i w pack a

def flagScanAt {n : Nat} (f : Code 4) (q w pack a : Term n) : Term n :=
  flagAt (flagScan f) q w pack a

theorem flagAdvance_at {n : Nat} (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4))))
    (q w pack a : Term n) :
    Derives [] (.imp (.and (.not (.eq q C0))
      (.and (.eq (flagScanAt f (mspT q C1) w pack a) C1) (.eq (flagAt f (lenT (mspT q C1)) w pack a) C1)))
      (.eq (flagScanAt f q w pack a) C1)) := by
  let p : Term 4 := mspT (.var 0) C1
  have h := flagAdvance4 f hf
  have hsub : subst (changeFirst p) (flagDesc f) =
    .and (.eq (appY (flagScan f) p) C1) (.eq (appY f (lenT p)) C1) := by
    unfold flagDesc
    simp only [subst,subst_appY_first,subst_const_one,subst_lenT,substTerm,changeFirst]
    rfl
  rw [←msT_eq] at h
  rw [show mspT (.var 0 : Term 4) one = p by rfl, hsub] at h
  let s := app4Sub q w pack a
  have hS := Derives.sub s h
  have h0 : s 0=q := rfl
  have hp : substTerm s p=mspT q C1 := by
    simp only [p,mspT,subst_binary,subst_const_one,substTerm,h0]
  simpa only [List.map_nil,subst,subst_const_zero,subst_const_one,subst_appY4,
    subst_lenT,hp,substTerm,h0,flagScanAt,flagAt,s] using hS

def flag5Sub {n : Nat} (q i w pack a : Term n) : Sub 5 n :=
  Fin.cases q (Fin.cases i (Fin.cases w (Fin.cases pack (fun _=>a))))

theorem subst_idx4 {n : Nat} (q i w pack a : Term n) (f : Code 4) (t : Term 5) :
    substTerm (flag5Sub q i w pack a) (idxCode f t) =
      flagAt f (substTerm (flag5Sub q i w pack a) t) w pack a := by
  unfold idxCode flagAt quaternary
  change Term.app f _ = Term.app f _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases <;> rfl

theorem flagAll_at {n : Nat} (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4))))
    (q i w pack a : Term n) :
    Derives [] (.imp (.and (.eq (flagScanAt f q w pack a) C1) (strictF i (lenT q)))
       (.eq (flagAt f i w pack a) C1)) := by
  have h := reopen_first _ (flagAll_paid f hf)
  change Derives [] (flagAllInv f yvar) at h
  let s := flag5Sub q i w pack a
  have hS := Derives.sub s h
  have h0 : s 0=q := rfl
  have h1 : s 1=i := rfl
  simpa only [flagAllInv,passAt,strictF,List.map_nil,subst,subst_idx4,
    subst_lenT,substTerm,subst_const_one,yvar,qvar,h0,h1,flagScanAt,s] using hS

theorem flagBase_at {n : Nat} (f : Code 4) (w pack a : Term n) :
    Derives [] (.eq (flagScanAt f C0 w pack a) C1) := by
  have h := Derives.sub (app4Sub C0 w pack a) (scan_zero_rec (flagStep f))
  simpa only [List.map_nil,subst,subst_appY4,subst_zero_hist,subst_const_one,flagScanAt,flagAt,flagScan] using h

theorem flagScan_congr {n : Nat} {Γ : List (Form n)} (f : Code 4) (q r w pack a : Term n)
    (he : Derives Γ (.eq q r)) :
    Derives Γ (.eq (flagScanAt f q w pack a) (flagScanAt f r w pack a)) := by
  let P : Form (n+1) := .eq (weaken (flagScanAt f q w pack a))
    (flagScanAt f (.var 0) (weaken w) (weaken pack) (weaken a))
  have hp (t : Term n) : instanceOf P t =
      .eq (flagScanAt f q w pack a) (flagScanAt f t w pack a) := by
    unfold P instanceOf subst
    rw [subst_weaken_term]
    unfold flagScanAt flagAt
    simp only [subst_quaternary,subst_weaken_term,substTerm]
    rfl
  rw [←hp r]
  apply Derives.eqReplace P q r he
  rw [hp q]; exact Derives.eqRefl _

theorem subst_slice_at {n m : Nat} (s : Sub n m) (w pack i : Term n) :
    substTerm s (sliceT w pack i) = sliceT (substTerm s w) (substTerm s pack) (substTerm s i) := by
  simp only [sliceT,mspT,mulT,subst_binary,subst_lenT]

theorem subst_row_at {n m : Nat} (s : Sub n m) (w pack i k : Term n) :
    substTerm s (rowField w pack i k) =
      rowField (substTerm s w) (substTerm s pack) (substTerm s i) (substTerm s k) := by
  simp only [rowField,subst_slice_at,addT,mulT,subst_binary,subst_c5]

theorem rowFlag_expand {n : Nat} (i w pack a : Term n) :
    Derives [] (.eq (flagAt rowSatFlag i w pack a) (binary satCode (rowField w pack i C0) a)) := by
  let t : Term 4 := binary satCode (rowField (.var 1) (.var 2) (.var 0) C0) (.var 3)
  have h : Derives [] (.eq (.app rowSatFlag (vars 4)) t) := by
    change Derives [] (.eq (.app (.compose t) (vars 4)) t)
    exact Derives.ax (Ax.term t)
  have hs := Derives.sub (app4Sub i w pack a) h
  have hL : substTerm (app4Sub i w pack a) (.app rowSatFlag (vars 4)) = flagAt rowSatFlag i w pack a := rfl
  rw [List.map_nil] at hs
  change Derives [] (.eq (substTerm (app4Sub i w pack a) (.app rowSatFlag (vars 4)))
     (substTerm (app4Sub i w pack a) t)) at hs
  rw [hL] at hs
  simpa only [t,subst_binary,subst_row_at,subst_const_zero,substTerm,app4Sub] using hs

theorem baseFlag_expand {n : Nat} (i w pack a : Term n) :
    Derives [] (.eq (flagAt baseSatFlag i w pack a) (binary satCode (sliceT w pack i) a)) := by
  let t : Term 4 := binary satCode (sliceT (.var 1) (.var 2) (.var 0)) (.var 3)
  have h : Derives [] (.eq (.app baseSatFlag (vars 4)) t) := by
    change Derives [] (.eq (.app (.compose t) (vars 4)) t)
    exact Derives.ax (Ax.term t)
  have hs := Derives.sub (app4Sub i w pack a) h
  have hL : substTerm (app4Sub i w pack a) (.app baseSatFlag (vars 4)) = flagAt baseSatFlag i w pack a := rfl
  rw [List.map_nil] at hs
  change Derives [] (.eq (substTerm (app4Sub i w pack a) (.app baseSatFlag (vars 4)))
     (substTerm (app4Sub i w pack a) t)) at hs
  rw [hL] at hs
  simpa only [t,subst_binary,subst_slice_at,substTerm,app4Sub] using hs

def proofAt {n : Nat} (c w base bc rows cap : Term n) : Term n :=
  .app proofCode (Fin.cases c (Fin.cases w (Fin.cases base (Fin.cases bc (Fin.cases rows (fun _=>cap))))))

def row8Sub {n : Nat} (c p w base bc rows cap a : Term n) : Sub 8 n :=
  Fin.cases c (Fin.cases p (Fin.cases w (Fin.cases base (Fin.cases bc (Fin.cases rows (Fin.cases cap (fun _=>a)))))))

def row7Sub {n : Nat} (c p w base bc rows cap : Term n) : Sub 7 n :=
  Fin.cases c (Fin.cases p (Fin.cases w (Fin.cases base (Fin.cases bc (Fin.cases rows (fun _=>cap))))))

theorem rowLift_sub {n : Nat} (c p w base bc rows cap a : Term n) (t : Term 7) :
    substTerm (row8Sub c p w base bc rows cap a) (rowLiftTerm t) =
    substTerm (row7Sub c p w base bc rows cap) t := by
  unfold rowLiftTerm
  rw [subst_term_comp]
  congr; funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              have he : j=0 := by apply Fin.ext; omega
              subst j
              rfl

theorem rowAt_source {n : Nat} (c p w base bc rows cap a : Term n) :
  let i := lenT p
  let x := rowField w rows i C2
  let y := rowField w rows i C3
  let result := rowField w rows i C0
  Derives [] (.imp (.and (.and (.eq (proofAt c w base bc rows cap) C1) (strictF i (lenT c)))
    (.and (.imp (strictF x (lenT bc)) (sat1F (sliceT w base x) a))
      (.and (.imp (strictF x i) (sat1F (rowField w rows x C0) a))
        (.imp (strictF y i) (sat1F (rowField w rows y C0) a))))) (sat1F result a)) := by
  dsimp only
  let s := row8Sub c p w base bc rows cap a
  have h := Derives.sub s rowAssignment_source
  have hL : subst s rowPass8 =
      .and (.eq (proofAt c w base bc rows cap) C1) (strictF (lenT p) (lenT c)) := by
    unfold rowPass8 passAt strictF
    have hcomp (t : Term 7) : substTerm s (substTerm rowLift t) =
      substTerm (row7Sub c p w base bc rows cap) t := rowLift_sub c p w base bc rows cap a t
    simp only [subst,hcomp,subst_const_one,subst_lenT]
    have hp : substTerm (row7Sub c p w base bc rows cap) (idxCode proofCode yvar) =
      proofAt c w base bc rows cap := by
      unfold idxCode proofAt
      change Term.app proofCode _ = Term.app proofCode _
      congr; funext j
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>cases j using Fin.cases with
            | zero=>rfl
            | succ j=>cases j using Fin.cases <;> rfl
    rw [hp]
    rfl
  have hA : substTerm s A8=a := rfl
  simpa only [List.map_nil,rowAssignmentClaim,subst,hL,priorSat8,sat1F,strictF,
      subst_binary,rowLift_sub,subst_row_at,subst_slice_at,subst_lenT,subst_const_zero,
      subst_const_one,subst_c2,subst_c3,rowResult,rowPremise,rowU,rowV,rowX,rowY,rowI,
      rowW,rowBase,rowBC,rowPack,substTerm,qvar,hA,s] using h

def soundHead {n : Nat} (q c w base bc rows cap a : Term n) : Form n :=
  .and (.le (lenT q) (lenT c))
    (.and (.eq (proofAt c w base bc rows cap) C1) (.eq (flagScanAt baseSatFlag bc w base a) C1))

def globalSoundF {n : Nat} (q c w base bc rows cap a : Term n) : Form n :=
  .imp (soundHead q c w base bc rows cap a) (.eq (flagScanAt rowSatFlag q w rows a) C1)

theorem global_base {n : Nat} (c w base bc rows cap a : Term n) :
    Derives [] (globalSoundF C0 c w base bc rows cap a) := by
  apply Derives.impI
  exact weak0 (flagBase_at rowSatFlag w rows a)

theorem basePrior {n : Nat} {Γ : List (Form n)} (i w base bc a : Term n)
    (h : Derives Γ (.eq (flagScanAt baseSatFlag bc w base a) C1)) :
    Derives Γ (.imp (strictF i (lenT bc)) (sat1F (sliceT w base i) a)) := by
  apply Derives.impI
  have hi : Derives (strictF i (lenT bc)::Γ) (strictF i (lenT bc)) := Derives.hyp (by simp)
  have hf := Derives.impE (weak0 (flagAll_at baseSatFlag baseSatFlag_bool bc i w base a))
    (Derives.andI (wcons _ h) hi)
  exact eq_trans_obj (eq_symm_object (weak0 (baseFlag_expand i w base a))) hf

theorem rowPrior {n : Nat} {Γ : List (Form n)} (i w rows q a : Term n)
    (h : Derives Γ (.eq (flagScanAt rowSatFlag q w rows a) C1)) :
    Derives Γ (.imp (strictF i (lenT q)) (sat1F (rowField w rows i C0) a)) := by
  apply Derives.impI
  have hi : Derives (strictF i (lenT q)::Γ) (strictF i (lenT q)) := Derives.hyp (by simp)
  have hf := Derives.impE (weak0 (flagAll_at rowSatFlag rowSatFlag_bool q i w rows a))
    (Derives.andI (wcons _ h) hi)
  exact eq_trans_obj (eq_symm_object (weak0 (rowFlag_expand i w rows a))) hf

-- Fixed original full proof clock c. PIND acts only on q, with |q|≤|c|.
-- All earlier rows are paid by the aggregate at the immediate half.
theorem global_half {n : Nat} (q c w base bc rows cap a : Term n) :
    Derives [] (.imp (globalSoundF (mspT q C1) c w base bc rows cap a)
      (globalSoundF q c w base bc rows cap a)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let head := soundHead q c w base bc rows cap a
  let prior := globalSoundF p c w base bc rows cap a
  let Γ : List (Form n) := [head,prior]
  have h : Derives Γ head := Derives.hyp (by simp [Γ])
  have ih : Derives Γ prior := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have hz : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    exact eq_trans_obj (flagScan_congr rowSatFlag q C0 w rows a hz) (weak0 (flagBase_at rowSatFlag w rows a))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) := by
      simpa only [msT_eq,p] using Derives.impE (weak0 (len_half_obj q)) hn
    have hPaid := replace_le_left hl (wcons _ (Derives.andL h))
    have hp := succ_le_lower (lenT p) (lenT c) hPaid
    have hs : Derives Δ (strictF (lenT p) (lenT c)) :=
      Derives.andI hp (succ_le_neq (lenT p) (lenT c) hPaid)
    have hfull : Derives Δ (.eq (proofAt c w base bc rows cap) C1) :=
      wcons _ (Derives.andL (Derives.andR h))
    have hbase : Derives Δ (.eq (flagScanAt baseSatFlag bc w base a) C1) :=
      wcons _ (Derives.andR (Derives.andR h))
    have hprev : Derives Δ (.eq (flagScanAt rowSatFlag p w rows a) C1) :=
      Derives.impE (wcons _ ih) (Derives.andI hp (Derives.andI hfull hbase))
    let i := lenT p
    let x := rowField w rows i C2
    let y := rowField w rows i C3
    have hX := basePrior x w base bc a hbase
    have hU := rowPrior x w rows p a hprev
    have hV := rowPrior y w rows p a hprev
    have hRow : Derives Δ (sat1F (rowField w rows i C0) a) :=
      Derives.impE (weak0 (rowAt_source c p w base bc rows cap a))
        (Derives.andI (Derives.andI hfull hs) (Derives.andI hX (Derives.andI hU hV)))
    have hflag : Derives Δ (.eq (flagAt rowSatFlag i w rows a) C1) :=
      eq_trans_obj (weak0 (rowFlag_expand i w rows a)) hRow
    exact Derives.impE (weak0 (flagAdvance_at rowSatFlag rowSatFlag_bool q w rows a))
      (Derives.andI hn (Derives.andI hprev hflag))

def globalOpen : OpenFormula 8 :=
  .imp (.and (.le (lenT (.var 0)) (lenT (.var 1)))
    (.and (.eq (proofAt (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) C1)
      (.eq (flagScanAt baseSatFlag (.var 4) (.var 2) (.var 3) (.var 7)) C1)))
    (.eq (flagScanAt rowSatFlag (.var 0) (.var 2) (.var 5) (.var 7)) C1)

theorem subst_proofAt {n m : Nat} (s : Sub n m) (c w base bc rows cap : Term n) :
    substTerm s (proofAt c w base bc rows cap) =
      proofAt (substTerm s c) (substTerm s w) (substTerm s base) (substTerm s bc) (substTerm s rows) (substTerm s cap) := by
  unfold proofAt
  change Term.app proofCode _ = Term.app proofCode _
  congr; funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases <;> rfl

theorem subst_global {n m : Nat} (s : Sub n m) (q c w base bc rows cap a : Term n) :
    subst s (globalSoundF q c w base bc rows cap a) =
      globalSoundF (substTerm s q) (substTerm s c) (substTerm s w) (substTerm s base)
        (substTerm s bc) (substTerm s rows) (substTerm s cap) (substTerm s a) := by
  simp only [globalSoundF,soundHead,flagScanAt,flagAt,subst,subst_lenT,subst_const_one,
    subst_proofAt,subst_quaternary]

theorem global_paid : Derives [] (.all (embedOpen globalOpen)) := by
  have hE : embedOpen globalOpen = globalSoundF (.var 0 : Term 8) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) := rfl
  have hb : Derives [] (pindBase globalOpen) := by
    unfold pindBase instanceOf
    rw [hE,subst_global]
    exact global_base _ _ _ _ _ _ _
  have hs : Derives [] (.all (.imp (pindParent globalOpen) (embedOpen globalOpen))) := by
    apply Derives.allI
    unfold pindParent
    rw [hE,subst_global]
    simpa only [List.map_nil,substTerm,msT_eq] using
      global_half (.var 0 : Term 8) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction globalOpen)) hb) hs

theorem archived_global_paid : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen globalOpen))) :=
  exact_archived_transfer _ global_paid

theorem global_at {n : Nat} (q c w base bc rows cap a : Term n) :
    Derives [] (globalSoundF q c w base bc rows cap a) := by
  have h := reopen_first _ global_paid
  change Derives [] (globalSoundF (.var 0 : Term 8) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) at h
  have hs := Derives.sub (row8Sub q c w base bc rows cap a) h
  rw [subst_global] at hs
  exact hs

theorem globalFull {n : Nat} {Γ : List (Form n)} (c w base bc rows cap a : Term n)
    (hp : Derives Γ (.eq (proofAt c w base bc rows cap) C1))
    (hb : Derives Γ (.eq (flagScanAt baseSatFlag bc w base a) C1)) :
    Derives Γ (.eq (flagScanAt rowSatFlag c w rows a) C1) :=
  Derives.impE (weak0 (global_at c c w base bc rows cap a))
    (Derives.andI (weak0 (refl_source (lenT c))) (Derives.andI hp hb))

def fullRowSoundF {n : Nat} (i c w base bc rows cap a : Term n) : Form n :=
  .imp (.and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (flagScanAt baseSatFlag bc w base a) C1) (strictF i (lenT c))))
    (sat1F (rowField w rows i C0) a)

theorem fullRowSound_source {n : Nat} (i c w base bc rows cap a : Term n) :
    Derives [] (fullRowSoundF i c w base bc rows cap a) := by
  apply Derives.impI
  let H : Form n := .and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (flagScanAt baseSatFlag bc w base a) C1) (strictF i (lenT c)))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hfull := globalFull c w base bc rows cap a (Derives.andL h) (Derives.andL (Derives.andR h))
  exact Derives.impE (rowPrior i w rows c a hfull) (Derives.andR (Derives.andR h))

def goalAt {n : Nat} (c w rows lc gs : Term n) : Term n :=
  .app goalCode (Fin.cases c (Fin.cases w (Fin.cases rows (Fin.cases lc (fun _=>gs)))))

def goal6Sub {n : Nat} (c p w rows lc gs : Term n) : Sub 6 n :=
  Fin.cases c (Fin.cases p (Fin.cases w (Fin.cases rows (Fin.cases lc (fun _=>gs)))))

theorem goal6_idx {n : Nat} (c p w rows lc gs : Term n) :
    substTerm (goal6Sub c p w rows lc gs) (idxCode goalCode yvar) = goalAt c w rows lc gs := by
  unfold idxCode goalAt
  change Term.app goalCode _ = Term.app goalCode _
  congr; funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases <;> rfl

theorem goalEq_at {n : Nat} (c p w rows lc gs : Term n) :
  let j := mulT C2 (lenT p)
  let i := sliceT w gs j
  let want := sliceT w gs (succT j)
  Derives [] (.imp (.and (.eq (goalAt c w rows lc gs) C1) (strictF (lenT p) (lenT c)))
        (.and (strictF i (lenT lc)) (.eq want (rowField w rows i C0)))) := by
  dsimp only
  let s := goal6Sub c p w rows lc gs
  have h := Derives.sub s goal_receipt_equality_source
  have hL : substTerm s (idxCode goalCode (.var 0)) = goalAt c w rows lc gs := goal6_idx _ _ _ _ _ _
  have h0 : s 0=c := rfl
  have h1 : s 1=p := rfl
  have h2 : s 2=w := rfl
  have h3 : s 3=rows := rfl
  have h4 : s 4=lc := rfl
  have h5 : s 5=gs := rfl
  simpa only [List.map_nil,subst,passAt,strictF,goalLocalEquality,hL,subst_const_one,
    subst_const_zero,subst_c2,subst_lenT,subst_succT,subst_row_at,subst_slice_at,mulT,
    subst_binary,substTerm,qvar,yvar,h0,h1,h2,h3,h4,h5] using h

-- The unchanged original accepted goal checker certifies the exact desired
-- clause as satisfied, with its own goal clock gc and the original proof clock c.
def goalSoundF {n : Nat} (p gc c w base bc rows cap gs a : Term n) : Form n :=
  let j := mulT C2 (lenT p)
  let want := sliceT w gs (succT j)
  .imp (.and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (flagScanAt baseSatFlag bc w base a) C1)
      (.and (.eq (goalAt gc w rows c gs) C1) (strictF (lenT p) (lenT gc)))))
    (sat1F want a)

theorem goalSound_source {n : Nat} (p gc c w base bc rows cap gs a : Term n) :
    Derives [] (goalSoundF p gc c w base bc rows cap gs a) := by
  apply Derives.impI
  let H : Form n := .and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (flagScanAt baseSatFlag bc w base a) C1)
      (.and (.eq (goalAt gc w rows c gs) C1) (strictF (lenT p) (lenT gc))))
  let Γ : List (Form n) := [H]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  let j := mulT C2 (lenT p)
  let i := sliceT w gs j
  let want := sliceT w gs (succT j)
  have he : Derives Γ (.and (strictF i (lenT c)) (.eq want (rowField w rows i C0))) :=
    Derives.impE (weak0 (goalEq_at gc p w rows c gs)) (Derives.andR (Derives.andR h))
  have hs : Derives Γ (sat1F (rowField w rows i C0) a) :=
    Derives.impE (weak0 (fullRowSound_source i c w base bc rows cap a))
      (Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h)) (Derives.andL he)))
  exact eq_trans_obj (binary_congr_left satCode want (rowField w rows i C0) a (Derives.andR he)) hs

theorem archived_fullRowSound : Archived.PrintedProvable (Archived.closeAll
    (fullRowSoundF (.var 0 : Term 8) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))) :=
  exact_archived_transfer _ (fullRowSound_source _ _ _ _ _ _ _ _)

theorem archived_goalSound : Archived.PrintedProvable (Archived.closeAll
    (goalSoundF (.var 0 : Term 10) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9))) :=
  exact_archived_transfer _ (goalSound_source _ _ _ _ _ _ _ _ _ _)

#print axioms flagAdvance4
#print axioms flagAdvance_at
#print axioms flagAll_at
#print axioms flagBase_at
#print axioms rowFlag_expand
#print axioms baseFlag_expand
#print axioms rowAt_source
#print axioms basePrior
#print axioms rowPrior
#print axioms global_half
#print axioms global_paid
#print axioms archived_global_paid
#print axioms global_at
#print axioms globalFull
#print axioms fullRowSound_source
#print axioms goalEq_at
#print axioms goalSound_source
#print axioms archived_fullRowSound
#print axioms archived_goalSound
end
end D2138
