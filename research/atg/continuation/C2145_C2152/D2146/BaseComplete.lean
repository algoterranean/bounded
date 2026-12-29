namespace D2146
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138
noncomputable section
set_option maxHeartbeats 6000000

-- Universal explicit numeric flag satisfaction, with the genuine paid carrier b.
def numericFlagBody {n : Nat} (f : Code 4) (b w pack a : Term n) : Form (n+1) :=
  .imp (strictF (.var 0) (lenT (weaken b)))
       (.eq (flagAt f (.var 0) (weaken w) (weaken pack) (weaken a)) C1)

def numericFlagAll {n : Nat} (f : Code 4) (b w pack a : Term n) : Form n :=
  .all (numericFlagBody f b w pack a)

theorem numericFlag_sub {n m : Nat} (s : Sub n m) (f : Code 4) (b w pack a : Term n) :
    subst s (numericFlagAll f b w pack a) =
    numericFlagAll f (substTerm s b) (substTerm s w) (substTerm s pack) (substTerm s a) := by
  simp only [numericFlagAll,numericFlagBody,subst,strictF,flagAt,subst_quaternary,
    subst_lenT,lift_subst_weaken,subst_const_one,substTerm,liftSub]
  rfl

theorem subst_shift_weaken {n : Nat} : (t : Term n) →
    substTerm (shiftSub n) t = weaken t
  | .var _=>rfl
  | .app f ts=>by
    change Term.app f _ = Term.app f _
    congr; funext j; exact subst_shift_weaken (ts j)

theorem numericFlag_up {n : Nat} (f : Code 4) (b w pack a : Term n) :
    up (numericFlagAll f b w pack a) =
    numericFlagAll f (weaken b) (weaken w) (weaken pack) (weaken a) := by
  unfold up
  rw [numericFlag_sub]; simp only [subst_shift_weaken]

theorem numericFlag_at {n : Nat} {Γ : List (Form n)} (f : Code 4) (i b w pack a : Term n)
    (h : Derives Γ (numericFlagAll f b w pack a)) :
    Derives Γ (.imp (strictF i (lenT b)) (.eq (flagAt f i w pack a) C1)) := by
  have hs := Derives.allE i h
  simpa only [numericFlagBody,instanceOf,subst,strictF,subst_lenT,flagAt,subst_quaternary,
    substTerm,plug,subst_weaken_term,subst_const_one] using hs

def flagInv {n : Nat} (f : Code 4) (q b w pack a : Term n) : Form n :=
  .imp (.le (lenT q) (lenT b)) (.eq (flagScanAt f q w pack a) C1)

theorem flagInv_sub {n m : Nat} (s : Sub n m) (f : Code 4) (q b w pack a : Term n) :
    subst s (flagInv f q b w pack a) =
      flagInv f (substTerm s q) (substTerm s b) (substTerm s w) (substTerm s pack) (substTerm s a) := by
  simp only [flagInv,subst,subst_lenT,flagScanAt,flagAt,subst_quaternary,subst_const_one]

-- Numerically universal premise remains fixed, outside the open PIND
-- invariant. Every actual scan step is driven by its paid prefix length.
theorem flag_complete_half {n : Nat} (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4))))
    (q b w pack a : Term n) :
    Derives [numericFlagAll f b w pack a]
      (.imp (flagInv f (mspT q C1) b w pack a) (flagInv f q b w pack a)) := by
  apply Derives.impI; apply Derives.impI
  let p := mspT q C1
  let H := numericFlagAll f b w pack a
  let prior := flagInv f p b w pack a
  let Γ : List (Form n) := [.le (lenT q) (lenT b),prior,H]
  have h : Derives Γ (.le (lenT q) (lenT b)) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ prior := Derives.hyp (by simp [Γ])
  have hall : Derives Γ H := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq q C0)))
  · have hz : Derives (.eq q C0::Γ) (.eq q C0) := Derives.hyp (by simp)
    exact eq_trans_obj (flagScan_congr f q C0 w pack a hz) (weak0 (flagBase_at f w pack a))
  · let Δ := .not (.eq q C0)::Γ
    have hn : Derives Δ (.not (.eq q C0)) := Derives.hyp (by simp [Δ])
    have hl : Derives Δ (.eq (lenT q) (succT (lenT p))) :=
      Derives.impE (weak0 (len_half_obj q)) hn
    have hpaid := replace_le_left hl (wcons _ h)
    have hp := succ_le_lower (lenT p) (lenT b) hpaid
    have hs : Derives Δ (strictF (lenT p) (lenT b)) :=
      Derives.andI hp (succ_le_neq _ _ hpaid)
    have hprev : Derives Δ (.eq (flagScanAt f p w pack a) C1) :=
      Derives.impE (wcons _ ih) hp
    have hflag : Derives Δ (.eq (flagAt f (lenT p) w pack a) C1) :=
      Derives.impE (numericFlag_at f (lenT p) b w pack a (wcons _ hall)) hs
    exact Derives.impE (weak0 (flagAdvance_at f hf q w pack a))
      (Derives.andI hn (Derives.andI hprev hflag))

def flagInvOpen (f : Code 4) : OpenFormula 5 :=
  .imp (.le (lenT (.var 0)) (lenT (.var 1)))
       (.eq (flagScanAt f (.var 0) (.var 2) (.var 3) (.var 4)) C1)

theorem flag_complete_paid (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4)))) :
    Derives [numericFlagAll f (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)]
      (.all (embedOpen (flagInvOpen f))) := by
  let H := numericFlagAll f (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)
  have hE : embedOpen (flagInvOpen f) =
      flagInv f (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4) := rfl
  have hb : Derives [H] (pindBase (flagInvOpen f)) := by
    unfold pindBase instanceOf
    rw [hE,flagInv_sub]
    apply Derives.impI
    exact weak0 (flagBase_at f (.var 1 : Term 4) (.var 2) (.var 3))
  have hs : Derives [H] (.all (.imp (pindParent (flagInvOpen f)) (embedOpen (flagInvOpen f)))) := by
    apply Derives.allI
    change Derives [up H] _
    unfold H
    rw [numericFlag_up]
    unfold pindParent
    rw [hE,flagInv_sub]
    simpa only [substTerm,msT_eq] using flag_complete_half f hf
      (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4)
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction (flagInvOpen f))) hb) hs

theorem flag_complete_at {n : Nat} (f : Code 4) (hf : Derives [] (boolForm (.app f (vars 4))))
    (b w pack a : Term n) :
    Derives [] (.imp (numericFlagAll f b w pack a) (.eq (flagScanAt f b w pack a) C1)) := by
  apply Derives.impI
  let H := numericFlagAll f b w pack a
  have h := Derives.sub (app4Sub b w pack a) (flag_complete_paid f hf)
  have hH : subst (app4Sub b w pack a) (numericFlagAll f (.var 0 : Term 4) (.var 1) (.var 2) (.var 3)) = H := by
    rw [numericFlag_sub]; rfl
  have hB : subst (app4Sub b w pack a) (.all (embedOpen (flagInvOpen f))) =
      .all (flagInv f (.var 0) (weaken b) (weaken w) (weaken pack) (weaken a)) := by
    change subst (app4Sub b w pack a) (.all (flagInv f (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4))) = _
    simp only [subst,flagInv_sub]
    rfl
  rw [List.map_cons,List.map_nil,hH,hB] at h
  have hI := Derives.allE b h
  have hI' : Derives [H] (flagInv f b b w pack a) := by
    simpa only [instanceOf,flagInv_sub,substTerm,plug,subst_weaken_term] using hI
  exact Derives.impE hI' (weak0 (refl_source (lenT b)))

def numericBaseBody {n : Nat} (bc w base a : Term n) : Form (n+1) :=
  .imp (strictF (.var 0) (lenT (weaken bc)))
       (sat1F (sliceT (weaken w) (weaken base) (.var 0)) (weaken a))

def numericBaseAll {n : Nat} (bc w base a : Term n) : Form n :=
  .all (numericBaseBody bc w base a)

theorem numericBase_sub {n m : Nat} (s : Sub n m) (bc w base a : Term n) :
    subst s (numericBaseAll bc w base a) =
    numericBaseAll (substTerm s bc) (substTerm s w) (substTerm s base) (substTerm s a) := by
  simp only [numericBaseAll,numericBaseBody,subst,strictF,sat1F,subst_binary,subst_slice_at,
    subst_lenT,lift_subst_weaken,subst_const_one,substTerm,liftSub]
  rfl

theorem numericBase_up {n : Nat} (bc w base a : Term n) :
    up (numericBaseAll bc w base a) =
    numericBaseAll (weaken bc) (weaken w) (weaken base) (weaken a) := by
  unfold up
  rw [numericBase_sub]
  simp only [subst_shift_weaken]

theorem numericBase_at {n : Nat} {Γ : List (Form n)} (i bc w base a : Term n)
    (h : Derives Γ (numericBaseAll bc w base a)) :
    Derives Γ (.imp (strictF i (lenT bc)) (sat1F (sliceT w base i) a)) := by
  have hs := Derives.allE i h
  simpa only [numericBaseBody,instanceOf,subst,strictF,sat1F,subst_slice_at,
    subst_binary,subst_lenT,substTerm,plug,subst_weaken_term,subst_const_one] using hs

theorem baseToFlag {n : Nat} (bc w base a : Term n) :
    Derives [] (.imp (numericBaseAll bc w base a)
      (numericFlagAll baseSatFlag bc w base a)) := by
  apply Derives.impI; apply Derives.allI
  let H := numericBaseAll bc w base a
  let W := weaken w
  let B := weaken base
  let A := weaken a
  let Limit := weaken bc
  let i : Term (n+1) := .var 0
  let L := strictF i (lenT Limit)
  change Derives [up H] (.imp L (.eq (flagAt baseSatFlag i W B A) C1))
  apply Derives.impI
  let Γ : List (Form (n+1)) := [L,up H]
  have h : Derives Γ (up H) := Derives.hyp (by simp [Γ])
  have h' : Derives Γ (numericBaseAll Limit W B A) := by
    unfold H at h
    rw [numericBase_up] at h; exact h
  have hi : Derives Γ L := Derives.hyp (by simp [Γ])
  have hs := Derives.impE (numericBase_at i Limit W B A h') hi
  exact eq_trans_obj (weak0 (baseFlag_expand i W B A)) hs

theorem baseComplete_source {n : Nat} (bc w base a : Term n) :
    Derives [] (.imp (numericBaseAll bc w base a) (.eq (flagScanAt baseSatFlag bc w base a) C1)) := by
  apply Derives.impI
  have h : Derives [numericBaseAll bc w base a] (numericBaseAll bc w base a) := Derives.hyp (by simp)
  exact Derives.impE (weak0 (flag_complete_at baseSatFlag baseSatFlag_bool bc w base a))
    (Derives.impE (weak0 (baseToFlag bc w base a)) h)

theorem baseSound_source {n : Nat} (bc w base a : Term n) :
    Derives [] (.imp (.eq (flagScanAt baseSatFlag bc w base a) C1) (numericBaseAll bc w base a)) := by
  apply Derives.impI; apply Derives.allI
  let H := Form.eq (flagScanAt baseSatFlag bc w base a) C1
  let W := weaken w
  let B := weaken base
  let A := weaken a
  let Limit := weaken bc
  let i : Term (n+1) := .var 0
  let L := strictF i (lenT Limit)
  change Derives [up H] (.imp L (sat1F (sliceT W B i) A))
  have h : Derives [up H] (up H) := Derives.hyp (by simp)
  have h' : Derives [up H] (.eq (flagScanAt baseSatFlag Limit W B A) C1) := by
    have he : up H = .eq (flagScanAt baseSatFlag Limit W B A) C1 := by
      unfold H up Limit W B A
      simp only [subst,subst_const_one,flagScanAt,flagAt,subst_quaternary,subst_shift_weaken]
    rw [←he]
    exact h
  exact basePrior i W B Limit A h'

theorem baseEquivalent_source {n : Nat} (bc w base a : Term n) :
    Derives [] (.and
      (.imp (numericBaseAll bc w base a) (.eq (flagScanAt baseSatFlag bc w base a) C1))
      (.imp (.eq (flagScanAt baseSatFlag bc w base a) C1) (numericBaseAll bc w base a))) :=
  Derives.andI (baseComplete_source bc w base a) (baseSound_source bc w base a)

theorem archived_baseEquivalent : Archived.PrintedProvable (Archived.closeAll
    (.and (.imp (numericBaseAll (.var 0 : Term 4) (.var 1) (.var 2) (.var 3))
      (.eq (flagScanAt baseSatFlag (.var 0) (.var 1) (.var 2) (.var 3)) C1))
      (.imp (.eq (flagScanAt baseSatFlag (.var 0) (.var 1) (.var 2) (.var 3)) C1)
       (numericBaseAll (.var 0) (.var 1) (.var 2) (.var 3))))) :=
  exact_archived_transfer _ (baseEquivalent_source _ _ _ _)

-- Exactly old satCode on an empty mask rejects for every original assignment.
theorem emptySat_source {n : Nat} (a : Term n) :
    Derives [] (.eq (binary satCode C0 a) C0) :=
  eq_trans_obj (satCode_expand C0 a) (satScan_zero3 C0 a)

-- A real passing full proof and goal packet with an actual empty goal
-- contradicts universal satisfaction of its explicit base masks.
def receiptRefutesF {n : Nat} (p gc c w base bc rows cap gs a : Term n) : Form n :=
  let want := sliceT w gs (succT (mulT C2 (lenT p)))
  .imp (.and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (goalAt gc w rows c gs) C1)
      (.and (strictF (lenT p) (lenT gc)) (.eq want C0))))
    (.not (numericBaseAll bc w base a))

theorem receiptRefutes_source {n : Nat} (p gc c w base bc rows cap gs a : Term n) :
    Derives [] (receiptRefutesF p gc c w base bc rows cap gs a) := by
  apply Derives.impI; apply Derives.notI
  let want := sliceT w gs (succT (mulT C2 (lenT p)))
  let H : Form n := .and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (goalAt gc w rows c gs) C1)
      (.and (strictF (lenT p) (lenT gc)) (.eq want C0)))
  let B := numericBaseAll bc w base a
  let Γ : List (Form n) := [B,H]
  have h : Derives Γ H := Derives.hyp (by simp [Γ])
  have hb : Derives Γ B := Derives.hyp (by simp [Γ])
  have hs := Derives.impE (weak0 (baseComplete_source bc w base a)) hb
  have hg : Derives Γ (sat1F want a) :=
    Derives.impE (weak0 (goalSound_source p gc c w base bc rows cap gs a))
      (Derives.andI (Derives.andL h) (Derives.andI hs
        (Derives.andI (Derives.andL (Derives.andR h)) (Derives.andL (Derives.andR (Derives.andR h))))))
  have he : Derives Γ (.eq (binary satCode want a) C0) :=
    eq_trans_obj (binary_congr_left satCode want C0 a (Derives.andR (Derives.andR (Derives.andR h))))
      (weak0 (emptySat_source a))
  exact zero_one_false (eq_trans_obj (eq_symm_object he) hg)

theorem archived_receiptRefutes : Archived.PrintedProvable (Archived.closeAll
    (receiptRefutesF (.var 0 : Term 10) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (.var 6) (.var 7) (.var 8) (.var 9))) :=
  exact_archived_transfer _ (receiptRefutes_source _ _ _ _ _ _ _ _ _ _)

-- Close the ordinary object existential over assignments, rather than
-- retaining a metatheoretic list of free-assignment instances.
def receiptHead {n : Nat} (p gc c w base bc rows cap gs : Term n) : Form n :=
  let want := sliceT w gs (succT (mulT C2 (lenT p)))
  .and (.eq (proofAt c w base bc rows cap) C1)
    (.and (.eq (goalAt gc w rows c gs) C1)
      (.and (strictF (lenT p) (lenT gc)) (.eq want C0)))

def baseExists {n : Nat} (bc w base : Term n) : Form n :=
  .some (numericBaseAll (weaken bc) (weaken w) (weaken base) (.var 0))

theorem subst_goalAt {n m : Nat} (s : Sub n m) (c w rows lc gs : Term n) :
    substTerm s (goalAt c w rows lc gs) =
      goalAt (substTerm s c) (substTerm s w) (substTerm s rows) (substTerm s lc) (substTerm s gs) := by
  unfold goalAt
  change Term.app goalCode _ = Term.app goalCode _
  congr; funext j; cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases <;> rfl

theorem receiptHead_sub {n m : Nat} (s : Sub n m) (p gc c w base bc rows cap gs : Term n) :
    subst s (receiptHead p gc c w base bc rows cap gs) =
      receiptHead (substTerm s p) (substTerm s gc) (substTerm s c) (substTerm s w)
        (substTerm s base) (substTerm s bc) (substTerm s rows) (substTerm s cap) (substTerm s gs) := by
  simp only [receiptHead,subst,strictF,subst_proofAt,subst_goalAt,subst_const_one,
    subst_const_zero,subst_slice_at,subst_lenT,subst_succT,mulT,subst_binary,subst_c2]

theorem receiptHead_up {n : Nat} (p gc c w base bc rows cap gs : Term n) :
    up (receiptHead p gc c w base bc rows cap gs) =
      receiptHead (weaken p) (weaken gc) (weaken c) (weaken w)
        (weaken base) (weaken bc) (weaken rows) (weaken cap) (weaken gs) := by
  unfold up; rw [receiptHead_sub]; simp only [subst_shift_weaken]

theorem receiptUnsat_source {n : Nat} (p gc c w base bc rows cap gs : Term n) :
    Derives [] (.imp (receiptHead p gc c w base bc rows cap gs) (.not (baseExists bc w base))) := by
  apply Derives.impI; apply Derives.notI
  let H := receiptHead p gc c w base bc rows cap gs
  let E := baseExists bc w base
  let Γ : List (Form n) := [E,H]
  have hx : Derives Γ E := Derives.hyp (by simp [Γ])
  apply Derives.exE hx
  let B := numericBaseAll (weaken bc) (weaken w) (weaken base) (.var 0)
  let Δ : List (Form (n+1)) := B::Γ.map up
  have hb : Derives Δ B := Derives.hyp (by simp [Δ])
  have hh : Derives Δ (up H) := Derives.hyp (by simp [Δ,Γ])
  unfold H at hh
  rw [receiptHead_up] at hh
  have hr := Derives.impE (weak0 (receiptRefutes_source (weaken p) (weaken gc) (weaken c) (weaken w)
      (weaken base) (weaken bc) (weaken rows) (weaken cap) (weaken gs) (.var 0))) hh
  exact Derives.notE hr hb

theorem archived_receiptUnsat : Archived.PrintedProvable (Archived.closeAll
    (.imp (receiptHead (.var 0 : Term 9) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
      (.not (baseExists (.var 5) (.var 3) (.var 4))))) :=
  exact_archived_transfer _ (receiptUnsat_source _ _ _ _ _ _ _ _ _)

#print axioms numericFlag_sub
#print axioms numericFlag_up
#print axioms numericFlag_at
#print axioms flagInv_sub
#print axioms flag_complete_half
#print axioms flag_complete_paid
#print axioms flag_complete_at
#print axioms numericBase_sub
#print axioms numericBase_up
#print axioms numericBase_at
#print axioms baseToFlag
#print axioms baseComplete_source
#print axioms baseSound_source
#print axioms baseEquivalent_source
#print axioms archived_baseEquivalent
#print axioms emptySat_source
#print axioms receiptRefutes_source
#print axioms archived_receiptRefutes
#print axioms subst_goalAt
#print axioms receiptHead_sub
#print axioms receiptHead_up
#print axioms receiptUnsat_source
#print axioms archived_receiptUnsat
end
end D2146
