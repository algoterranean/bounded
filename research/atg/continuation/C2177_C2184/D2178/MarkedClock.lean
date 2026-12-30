namespace D2178
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122
open D2146 D2154 D2162 D2170
noncomputable section
set_option maxHeartbeats 8000000

-- Primitive arithmetic shape established by D2170 now yields every
-- individual numeric bit fact, not just a standard all-ones interpretation.
def allOnesF {n : Nat} (x : Term n) : Form n :=
  .eq (succT x) (smashT x C1)

theorem shapeCongr {n : Nat} {Γ : List (Form n)} (x y : Term n)
    (he : Derives Γ (.eq x y)) (h : Derives Γ (allOnesF x)) :
    Derives Γ (allOnesF y) :=
  eq_trans_obj (eq_symm_object (unary_congr_obj .succ _ _ he))
    (eq_trans_obj h (smashOne_congr _ _ he))

theorem shapeZero {n : Nat} : Derives [] (allOnesF (C0:Term n)) :=
  eq_symm_object smashOne_zero

theorem shapeOdd {n : Nat} {Γ : List (Form n)} (x : Term n)
    (h : Derives Γ (allOnesF x)) (hn : Derives Γ (.not (.eq x C0))) :
    Derives Γ (.eq x (succT (mulT C2 (mspT x C1)))) := by
  let p := mspT x C1
  have hp : Derives Γ (.or (.eq x (mulT C2 p)) (.eq x (succT (mulT C2 p)))) := by
    have hh : Derives [] (.or (.eq x (mulT C2 p)) (.eq x (succT (mulT C2 p)))) := by
      simpa only [p,mulT_eq,msT_eq] using parity_obj x
    exact weak0 hh
  apply Derives.orE hp
  · have he : Derives (.eq x (mulT C2 p)::Γ) (.eq x (mulT C2 p)) := Derives.hyp (by simp)
    have h1 := unary_congr_obj .succ _ _ he
    have h2 : Derives (.eq x (mulT C2 p)::Γ) (.eq (smashT x C1) (mulT C2 (smashT p C1))) :=
      Derives.impE (weak0 (smashOne_half x)) (wcons _ hn)
    have h3 := eq_trans_obj (eq_symm_object h1) (eq_trans_obj (wcons _ h) h2)
    exact Derives.falseE (even_odd_contradiction _ _ (eq_symm_object h3))
  · exact Derives.hyp (by simp [p])

theorem shapeHalf {n : Nat} (x : Term n) :
    Derives [] (.imp (allOnesF x) (allOnesF (mspT x C1))) := by
  apply Derives.impI
  let p := mspT x C1
  let Γ : List (Form n) := [allOnesF x]
  have h : Derives Γ (allOnesF x) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq x C0)))
  · have he : Derives (.eq x C0::Γ) (.eq x C0) := Derives.hyp (by simp)
    have hZ := digit_half_at false x C0 (eq_trans_obj he (eq_symm_object (weak0 (mul_zero_obj C2))))
    exact shapeCongr C0 p (eq_symm_object hZ) (weak0 shapeZero)
  · let Δ := .not (.eq x C0)::Γ
    have hn : Derives Δ (.not (.eq x C0)) := Derives.hyp (by simp [Δ])
    have ho := shapeOdd x (wcons _ h) hn
    have h1 := unary_congr_obj .succ _ _ ho
    have h2 := eq_symm_object (weak0 (double_succ_obj p) : Derives Δ (.eq (mulT C2 (succT p)) (succT (succT (mulT C2 p)))))
    have h3 := Derives.impE (weak0 (smashOne_half x)) hn
    exact double_inj_source _ _ (eq_trans_obj (eq_symm_object h2)
      (eq_trans_obj (eq_symm_object h1) (eq_trans_obj (wcons _ h) h3)))

def allOnesTailF {n : Nat} (x i : Term n) : Form n :=
  .imp (allOnesF x) (allOnesF (mspT x i))
def allOnesTailO : OpenFormula 2 :=
  .imp (.eq (succT (.var 1)) (smashT (.var 1) C1))
    (.eq (succT (mspT (.var 1) (.var 0))) (smashT (mspT (.var 1) (.var 0)) C1))
theorem allOnesTailO_base : BaseOpen allOnesTailO := by
  let x : BaseTerm (Term.var (1 : Fin 2)) := BaseTerm.var _
  let i : BaseTerm (Term.var (0 : Fin 2)) := BaseTerm.var _
  let one : BaseTerm (C1 : Term 2) := BaseTerm.succ _ (fun _=>BaseTerm.zero _)
  let m := Z2163.baseMsp x i
  exact BaseOpen.imp (BaseOpen.eq (Z2163.baseSucc x) (Z2163.baseSmash x one))
    (BaseOpen.eq (Z2163.baseSucc m) (Z2163.baseSmash m one))

theorem allOnesTail_base {n : Nat} (x : Term n) : Derives [] (allOnesTailF x C0) := by
  apply Derives.impI
  have h : Derives [allOnesF x] (allOnesF x) := Derives.hyp (by simp)
  exact shapeCongr x (mspT x C0) (eq_symm_object (weak0 (msp_zero_obj x))) h

theorem allOnesTail_step {n : Nat} (x i : Term n) :
    Derives [] (.imp (allOnesTailF x i) (allOnesTailF x (succT i))) := by
  apply Derives.impI; apply Derives.impI
  let Γ : List (Form n) := [allOnesF x,allOnesTailF x i]
  have h : Derives Γ (allOnesF x) := Derives.hyp (by simp [Γ])
  have ih : Derives Γ (allOnesTailF x i) := Derives.hyp (by simp [Γ])
  have hi := Derives.impE ih h
  have hh := Derives.impE (weak0 (shapeHalf (mspT x i))) hi
  exact shapeCongr _ _ (weak0 (Z2163.tail_half x i)) hh

theorem allOnesTail_closed : Derives [] (.all (embedOpen allOnesTailO)) := by
  refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction allOnesTailO allOnesTailO_base)) ?_) ?_
  · simpa only [pindBase,allOnesTailO,allOnesTailF,allOnesF,embedOpen,instanceOf,subst,subst_binary,
      subst_const_one,subst_succT,substTerm,plug,smashT,mspT] using allOnesTail_base (.var 0 : Term 1)
  · apply Derives.allI
    simpa only [allOnesTailO,allOnesTailF,allOnesF,embedOpen,sindStep,subst,subst_binary,subst_const_one,
      subst_succT,substTerm,smashT,mspT] using allOnesTail_step (.var 1 : Term 2) (.var 0)

theorem allOnesTail_at {n : Nat} (x i : Term n) : Derives [] (allOnesTailF x i) := by
  have h := reopen_first _ allOnesTail_closed
  change Derives [] (allOnesTailF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases i (fun _=>x)) h
  simpa only [List.map_nil,allOnesTailF,allOnesF,subst,subst_binary,subst_const_one,subst_succT,substTerm,smashT,mspT] using hs

-- This is the literal per-bit demanded by the original unary degree guard
-- for every arbitrary numerical i within the actual binary word length.
theorem shapeBit_at {n : Nat} {Γ : List (Form n)} (x i : Term n)
    (h : Derives Γ (allOnesF x)) (hi : Derives Γ (strictF i (lenT x))) :
    Derives Γ (.eq (bitT x i) C1) := by
  let p := mspT x i
  have ht := Derives.impE (weak0 (allOnesTail_at x i)) h
  have hl := Derives.impE (weak0 (Z2163.tailLen x i)) (Derives.andL hi)
  have hz := Z2163.tail_nonzero x i hl (Derives.andR hi)
  have ho := shapeOdd p ht hz
  exact digit_low_at true p (mspT p C1) ho

def allOnesBitsBody {n : Nat} (x : Term n) : Form (n+1) :=
  .imp (strictF (.var 0) (lenT (weaken x))) (.eq (bitT (weaken x) (.var 0)) C1)
def allOnesBits {n : Nat} (x : Term n) : Form n := .all (allOnesBitsBody x)

theorem allOnesBits_sub {n m : Nat} (s : Sub n m) (x : Term n) :
    subst s (allOnesBits x) = allOnesBits (substTerm s x) := by
  simp only [allOnesBits,allOnesBitsBody,strictF,bitT,subst,subst_binary,subst_unary,subst_lenT,
    lift_subst_weaken,subst_const_one,substTerm,liftSub,mspT]
  rfl

theorem allOnesBits_at {n : Nat} {Γ : List (Form n)} (x i : Term n)
    (h : Derives Γ (allOnesBits x)) :
    Derives Γ (.imp (strictF i (lenT x)) (.eq (bitT x i) C1)) := by
  have hs := Derives.allE i h
  simpa only [allOnesBitsBody,strictF,bitT,instanceOf,subst,subst_binary,subst_unary,subst_lenT,
    subst_weaken_term,subst_const_one,substTerm,plug,mspT] using hs

theorem shapeBits_source {n : Nat} (x : Term n) :
    Derives [] (.imp (allOnesF x) (allOnesBits x)) := by
  apply Derives.impI; apply Derives.allI
  let H := allOnesF x
  let X := weaken x
  let i : Term (n+1) := .var 0
  let L := strictF i (lenT X)
  change Derives [up H] (.imp L (.eq (bitT X i) C1))
  apply Derives.impI
  let Γ : List (Form (n+1)) := [L,up H]
  have h : Derives Γ (up H) := Derives.hyp (by simp [Γ])
  have he : up H = allOnesF X := by
    unfold H X up
    simp only [allOnesF,subst,subst_binary,subst_succT,smashT,subst_const_one,subst_shift_weaken]
  rw [he] at h
  have hi : Derives Γ L := Derives.hyp (by simp [Γ])
  exact shapeBit_at X i h hi

theorem markedBits_source {n : Nat} (q : Term n) : Derives [] (allOnesBits (markedDegree q)) :=
  Derives.impE (shapeBits_source _) (marked_shape q)

theorem payloadBits_source {n : Nat} (q : Term n) : Derives [] (allOnesBits (mspT (markedDegree q) C1)) := by
  have h := Derives.impE (shapeBits_source (onesOf q)) (onesSelf_shape q)
  -- Equality substitution at the whole quantified formula is actual FOL.
  let P : Form (n+1) := allOnesBits (.var 0)
  have hr (t : Term n) : instanceOf P t = allOnesBits t := by
    unfold P instanceOf; rw [allOnesBits_sub]; rfl
  rw [←hr (onesOf q)] at h
  have hs := Derives.eqReplace P (onesOf q) (mspT (markedDegree q) C1) (eq_symm_object (marked_half q)) h
  rw [hr] at hs; exact hs

-- Exact high-marker decomposition: historical bit coordinates are
-- little-endian. The marked all-one word is payload + its first new power
-- of two, so dropping the high marker gives the same numerical payload
-- as the proved paid half (which drops the low one).
theorem highMarker_source {n : Nat} (q : Term n) :
    Derives [] (.eq (markedDegree q) (addT (smashT (mspT (markedDegree q) C1) C1) (mspT (markedDegree q) C1))) := by
  let p := onesOf q
  have h1 := unary_congr_obj .succ _ _ (eq_trans_obj (mulComm_at C2 p) (mulRightTwo p))
  have h2 := eq_symm_object (add_succ_obj p p)
  have h3 := binary_congr_right .add p _ _ (onesSelf_shape q)
  have h4 := addComm_at p (smashT p C1)
  have hp := eq_symm_object (marked_half q)
  have h5 := binary_congr_left .add _ _ p (smashOne_congr _ _ hp)
  have h6 := binary_congr_right .add (smashT (mspT (markedDegree q) C1) C1) _ _ hp
  exact eq_trans_obj h1 (eq_trans_obj h2 (eq_trans_obj h3 (eq_trans_obj h4 (eq_trans_obj h5 h6))))

theorem markerPayloadLen {n : Nat} (q : Term n) :
    Derives [] (.eq (lenT (mspT (markedDegree q) C1)) (lenT q)) :=
  eq_trans_obj (unary_congr_obj .len _ _ (marked_half q)) (Derives.andL (onesShape_at q))

theorem markerHighBit {n : Nat} (q : Term n) :
    Derives [] (.eq (bitT (markedDegree q) (lenT (mspT (markedDegree q) C1))) C1) := by
  have hl := marked_len q
  have hp := markerPayloadLen q
  have h0 : Derives [] (strictF (lenT q) (succT (lenT q))) := strict_self_succ (lenT q)
  have hi := strict_transport _ _ _ _ (eq_symm_object hp) (eq_symm_object hl) h0
  exact Derives.impE (allOnesBits_at _ _ (markedBits_source q)) hi

theorem markerPayloadBitsEqual {n : Nat} (q i : Term n) :
    Derives [] (.imp (strictF i (lenT (mspT (markedDegree q) C1)))
      (.eq (bitT (markedDegree q) i) (bitT (mspT (markedDegree q) C1) i))) := by
  apply Derives.impI
  let H := strictF i (lenT (mspT (markedDegree q) C1))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hp := Derives.impE (weak0 (allOnesBits_at _ i (payloadBits_source q))) h
  have hl := strict_transport _ _ _ _ (Derives.eqRefl i)
    (weak0 (markerPayloadLen q)) h
  have hm := strict_next_right _ _ hl
  have hm' := strict_transport _ _ _ _ (Derives.eqRefl i) (eq_symm_object (weak0 (marked_len q))) hm
  have hb := Derives.impE (weak0 (allOnesBits_at _ i (markedBits_source q))) hm'
  exact eq_trans_obj hb (eq_symm_object hp)

-- The exact old numerical evaluator (not D2154) now consumes the
-- all-ones unmarked degree from D2170.
theorem historicalMarkedCap {n : Nat} (q b B : Term n) :
    Derives [] (.imp (.le C1 B)
      (.eq (R2169.paidT (mspT (markedDegree q) C1) b B) (cappedT q b B))) := by
  apply Derives.impI
  have h : Derives [.le C1 B] (.le C1 B) := Derives.hyp (by simp)
  exact eq_trans_obj (Derives.impE (weak0 (R2169.recurrence_at (mspT (markedDegree q) C1) b B)) h)
    (weak0 (marked_cap q b B))

def oldCommonHead {m : Nat} (r q l c P b T a B n L : Term m) : Form m :=
  .and (.eq (R2169.paidT r c P) P)
    (.and (.eq (R2169.paidT q b T) T)
      (.and (.not (.eq q C0))
        (.and (.le C1 P) (.and (.le P B)
          (.and (.le C1 T) (.and (.le T B)
            (.and (.le c a) (.and (.le b a) (.and (.le C2 a)
              (.and (.le n a) (.le L (succT (lenT l)))))))))))))

theorem oldCommon_to_current {m : Nat} (r q l c P b T a B n L : Term m) :
    Derives [] (.imp (oldCommonHead r q l c P b T a B n L) (commonHead r q l c P b T a B n L)) := by
  apply Derives.impI
  let H := oldCommonHead r q l c P b T a B n L
  have h : Derives [H] H := Derives.hyp (by simp)
  have h0 := Derives.andR h
  have h1 := Derives.andR h0
  have h2 := Derives.andR h1
  have h3 := Derives.andR h2
  have h4 := Derives.andR h3
  have heP := Derives.impE (weak0 (R2169.recurrence_at r c P)) (Derives.andL h2)
  have heT := Derives.impE (weak0 (R2169.recurrence_at q b T)) (Derives.andL h4)
  exact Derives.andI (eq_trans_obj (eq_symm_object heP) (Derives.andL h))
    (Derives.andI (eq_trans_obj (eq_symm_object heT) (Derives.andL h0)) h1)

def oldWrapHead {m : Nat} (k : Nat) (r q l c P b T a B n L S : Term m) : Form m :=
  .and (oldCommonHead r q l c P b T a B n L)
    (.and (.le C1 S) (.and (.le S B)
      (.le S (capT B (mulT (numeral k) (boundedPow B (addT (addT P T) (addT n L)) k))))))

-- The explicit width carrier payment is separate: len(yTime)=S is supplied
-- by the physical elapsed record; from it construct actual S+1 columns.
def clockRowCarrier {m : Nat} (k : Nat) (r q l : Term m) : Term m :=
  newMarked k r q l
def clockColCarrier {m : Nat} (yTime : Term m) : Term m := markedDegree yTime

def oldClockInterface {m : Nat} (k : Nat) (r q l a S yTime : Term m) : Form m :=
  let u := clockRowCarrier k r q l
  let y := clockColCarrier yTime
  let d := conventionalDegree k r q l
  let payload := mspT u C1
  .and (.eq (R2169.paidT payload a S) S)
    (.and (.eq (R2169.paidT C0 a S) C1)
      (.and (.eq (lenT u) (succT d))
        (.and (.eq (lenT payload) d)
          (.and (.eq (lenT y) (succT S))
            (.and (.not (.eq payload C0))
              (.and (allOnesBits u)
                (.and (allOnesBits payload)
                  (.eq u (addT (smashT payload C1) payload)))))))))

theorem oldClockInterface_source {m : Nat} (k : Nat) (hk : 0<k) (r q l c P b T a B n L S yTime : Term m) :
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S))
      (oldClockInterface k r q l a S yTime)) := by
  apply Derives.impI
  let H := Form.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S)
  have h : Derives [H] H := Derives.hyp (by simp)
  have hW := Derives.andL h
  have hTime := Derives.andR h
  have hC := Derives.andL hW
  have hRest := Derives.andR hW
  have hS := Derives.andL hRest
  have hq := Derives.andL (Derives.andR (Derives.andR hC))
  have hNew : Derives [H] (wrapResult k r q l a S) :=
    Derives.impE (weak0 (wrapEndpointLeft_source k hk r q l c P b T a B n L S))
      (Derives.andI (Derives.impE (weak0 (oldCommon_to_current r q l c P b T a B n L)) hC) hRest)
  let u := clockRowCarrier k r q l
  let d := conventionalDegree k r q l
  let z := newCarrier k r q l
  let payload := mspT u C1
  have hOld : Derives [H] (.eq (R2169.paidT payload a S) S) :=
    eq_trans_obj (Derives.impE (weak0 (R2169.recurrence_at payload a S)) hS) (Derives.andL hNew)
  have hZ : Derives [H] (.eq (R2169.paidT C0 a S) C1) :=
    Derives.impE (weak0 (R2169.paid_zero a S)) hS
  have hLen : Derives [H] (.eq (lenT u) (succT d)) :=
    Derives.impE (weak0 (markedConventionalLen_source k hk r q l)) hq
  have hRawLen : Derives [H] (.eq (lenT payload) (lenT z)) := weak0 (markerPayloadLen z)
  have hCarrierLen := succ_inj_source _ _ (eq_trans_obj (eq_symm_object (weak0 (marked_len z) : Derives [H] _)) hLen)
  have hPL := eq_trans_obj hRawLen hCarrierLen
  have hYL := eq_trans_obj (weak0 (marked_len yTime)) (unary_congr_obj .succ _ _ hTime)
  have hPositive := Derives.andR (Derives.andR (Derives.andR hNew))
  exact Derives.andI hOld (Derives.andI hZ (Derives.andI hLen (Derives.andI hPL
    (Derives.andI hYL (Derives.andI hPositive (Derives.andI (weak0 (markedBits_source z))
      (Derives.andI (weak0 (payloadBits_source z)) (weak0 (highMarker_source z)))))))))

-- Exact primitive arbitrary-width smash arithmetic for the rectangular
-- packet. The old base has only smash(0,1)=1; derive smash(q,0)=1.
theorem mulStrictRight {n : Nat} {Γ : List (Form n)} (a b c : Term n)
    (ha : Derives Γ (.le C1 a)) (h : Derives Γ (strictF b c)) :
    Derives Γ (strictF (mulT a b) (mulT a c)) := by
  have hS := succ_le_intro b c (Derives.andL h) (Derives.andR h)
  have hm := Derives.impE (weak0 (mulR_source a (succT b) c)) hS
  have hl := Derives.impE (weak0 (addR_source (mulT a b) C1 a)) ha
  have he : Derives Γ (.eq (addT (mulT a b) C1) (succT (mulT a b))) :=
    eq_trans_obj (weak0 (add_succ_obj (mulT a b) C0))
      (unary_congr_obj .succ _ _ (weak0 (add_zero_obj _)))
  have h1 := replace_le_left he hl
  have h2 := replace_le_left (weak0 (mul_succ_obj a b)) hm
  have h3 := le_trans _ _ _ h1 h2
  exact Derives.andI (succ_le_lower _ _ h3) (succ_le_neq _ _ h3)

theorem mulCancelPositive {n : Nat} {Γ : List (Form n)} (a b c : Term n)
    (ha : Derives Γ (.le C1 a)) (h : Derives Γ (.eq (mulT a b) (mulT a c))) :
    Derives Γ (.eq b c) := by
  apply Derives.dne; apply Derives.notI
  let Δ := .not (.eq b c)::Γ
  have hn : Derives Δ (.not (.eq b c)) := Derives.hyp (by simp [Δ])
  apply Derives.orE (weak0 (total_source b c))
  · have hb : Derives (.le b c::Δ) (.le b c) := Derives.hyp (by simp)
    have hs := mulStrictRight a b c (wcons _ (wcons _ ha)) (Derives.andI hb (wcons _ hn))
    exact Derives.notE (Derives.andR hs) (wcons _ (wcons _ h))
  · have hc : Derives (.le c b::Δ) (.le c b) := Derives.hyp (by simp)
    have hn' : Derives (.le c b::Δ) (.not (.eq c b)) := by
      apply Derives.notI
      exact Derives.notE (wcons _ (wcons _ hn)) (eq_symm_object (Derives.hyp (by simp)))
    have hs := mulStrictRight a c b (wcons _ (wcons _ ha)) (Derives.andI hc hn')
    exact Derives.notE (Derives.andR hs) (eq_symm_object (wcons _ (wcons _ h)))

theorem smashRect_half {n : Nat} (q y : Term n) :
    Derives [] (.imp (.not (.eq y C0))
      (.eq (smashT q y) (mulT (smashT q C1) (smashT q (mspT y C1))))) := by
  have h : Derives [] (embedOpen (.imp (.not (.eq x z))
    (.and (.eq (sh x one) (mul two (sh (ms x one) one))) (.eq (sh ATG.BinaryPVBaseAxioms.y x) (mul (sh ATG.BinaryPVBaseAxioms.y one) (sh ATG.BinaryPVBaseAxioms.y (ms x one))))))) :=
    Derives.ax (Ax.base _ (by simp [basic12]))
  have h' : Derives [] (.imp (.not (.eq x C0))
      (.eq (smashT ATG.BinaryPVBaseAxioms.y x)
        (mulT (smashT ATG.BinaryPVBaseAxioms.y C1) (smashT ATG.BinaryPVBaseAxioms.y (mspT x C1))))) := by
    rw [smashT_eq,mulT_eq,smashT_eq,smashT_eq,msT_eq]
    apply Derives.impI
    have hh : Derives [.not (.eq x C0)] (.not (.eq x C0)) := Derives.hyp (by simp)
    exact Derives.andR (Derives.impE (weak0 h) hh)
  have hs := Derives.sub (Fin.cases y (fun _=>q)) h'
  simpa only [List.map_nil,subst,subst_binary,subst_const_zero,subst_const_one,substTerm,smashT,mspT,mulT,x,ATG.BinaryPVBaseAxioms.y] using hs

theorem mspOneOne {n : Nat} : Derives [] (.eq (mspT (C1:Term n) C1) C0) :=
  digit_half_at true C1 C0 (unary_congr_obj .succ _ _ (eq_symm_object (mul_zero_obj C2)))

theorem smashRect_zero {n : Nat} (q : Term n) : Derives [] (.eq (smashT q C0) C1) := by
  have h : Derives [] (.not (.eq (C1 : Term n) C0)) := succ_ne_zero_obj C0
  have he := Derives.impE (smashRect_half q C1) h
  have h1 := eq_trans_obj he (binary_congr_right .mul (smashT q C1) _ _
    (binary_congr_right .smash q _ _ mspOneOne))
  have h2 := eq_trans_obj (eq_symm_object h1) (eq_symm_object (mulRightOne (smashT q C1)))
  exact mulCancelPositive (smashT q C1) (smashT q C0) C1 (smashPos_at q) h2

theorem smashOneOne {n : Nat} : Derives [] (.eq (smashT (C1:Term n) C1) C2) := by
  have h : Derives [] (.not (.eq (C1 : Term n) C0)) := succ_ne_zero_obj C0
  have he := Derives.impE (smashOne_half C1) h
  have h1 : Derives [] (.eq (mulT C2 (smashT (mspT (C1:Term n) C1) C1)) (mulT C2 C1)) :=
    binary_congr_right .mul C2 _ _
      (eq_trans_obj (binary_congr_left .smash _ _ C1 mspOneOne) smashOne_zero)
  exact eq_trans_obj he (eq_trans_obj h1 (mulRightOne C2))

-- X=smash(q,y) is the genuine rectangular power-of-two boundary:
-- positive, length exactly payload cells + 1, and 2X=smash(X,1).
def rectangleF {n : Nat} (q y : Term n) : Form n :=
  let X := smashT q y
  .and (.le C1 X)
    (.and (.eq (lenT X) (succT (mulT (lenT q) (lenT y))))
      (.eq (smashT X C1) (mulT C2 X)))

theorem rectangle_base {n : Nat} (q : Term n) : Derives [] (rectangleF q C0) := by
  let X := smashT q C0
  have h := smashRect_zero q
  have hl := eq_trans_obj (binary_congr_right .mul (lenT q) _ _ len_zero_obj) (mul_zero_obj (lenT q))
  have hlen := eq_trans_obj (unary_congr_obj .len _ _ h)
    (eq_trans_obj D2170.lenOne (eq_symm_object (unary_congr_obj .succ _ _ hl)))
  have hshape := eq_trans_obj (smashOne_congr X C1 h)
    (eq_trans_obj smashOneOne (eq_symm_object (eq_trans_obj (binary_congr_right .mul C2 _ _ h) (mulRightOne C2))))
  exact Derives.andI (replace_le_right (eq_symm_object h) (refl_source C1)) (Derives.andI hlen hshape)

theorem rectangle_half {n : Nat} (q y : Term n) :
    Derives [] (.imp (rectangleF q (mspT y C1)) (rectangleF q y)) := by
  apply Derives.impI
  let p := mspT y C1
  let X := smashT q p
  let Y := smashT q y
  let Γ : List (Form n) := [rectangleF q p]
  have ih : Derives Γ (rectangleF q p) := Derives.hyp (by simp [Γ])
  apply Derives.orE (weak0 (em_obj (.eq y C0)))
  · have he : Derives (.eq y C0::Γ) (.eq y C0) := Derives.hyp (by simp)
    have hb : Derives (.eq y C0::Γ) (rectangleF q C0) := weak0 (rectangle_base q)
    let P : Form (n+1) := rectangleF (weaken q) (.var 0)
    have hp (t : Term n) : instanceOf P t = rectangleF q t := by
      simp only [P,instanceOf,rectangleF,subst,subst_binary,subst_const_one,subst_c2,subst_succT,
        subst_lenT,subst_weaken_term,substTerm,plug,smashT,mulT]
      rfl
    rw [←hp C0] at hb
    have ht := Derives.eqReplace P C0 y (eq_symm_object he) hb
    rw [hp] at ht; exact ht
  · let Δ := .not (.eq y C0)::Γ
    have hn : Derives Δ (.not (.eq y C0)) := Derives.hyp (by simp [Δ])
    have he : Derives Δ (.eq Y (Z2163.shifted q X)) := Derives.impE (weak0 (smashRect_half q y)) hn
    have hP : Derives Δ (rectangleF q p) := wcons _ ih
    have hPos : Derives Δ (.le C1 X) := Derives.andL hP
    have hnX := neqZero_of_positive X hPos
    have hprod := mul_mono C1 (smashT q C1) C1 X (weak0 (smashPos_at q)) hPos
    have hPosY : Derives Δ (.le C1 Y) :=
      replace_le_right (eq_symm_object he) (replace_le_left (weak0 (mulRightOne C1)) hprod)
    have hLen := Derives.impE (weak0 (Z2163.shiftLen q X)) hnX
    have hj := binary_congr_right .add (lenT q) _ _ (Derives.andL (Derives.andR hP))
    have ha : Derives Δ (.eq (addT (lenT q) (succT (mulT (lenT q) (lenT p))))
      (succT (addT (lenT q) (mulT (lenT q) (lenT p))))) :=
      weak0 (add_succ_obj (lenT q) (mulT (lenT q) (lenT p)))
    have hb := unary_congr_obj .succ _ _ (weak0 (addComm_at (lenT q) (mulT (lenT q) (lenT p))) : Derives Δ _)
    have hc := unary_congr_obj .succ _ _ (eq_symm_object (weak0 (mul_succ_obj (lenT q) (lenT p)) : Derives Δ _))
    have hd := unary_congr_obj .succ _ _ (binary_congr_right .mul (lenT q) _ _
      (eq_symm_object (Derives.impE (weak0 (len_half_obj y)) hn)))
    have hLenY := eq_trans_obj (unary_congr_obj .len _ _ he)
      (eq_trans_obj hLen (eq_trans_obj hj (eq_trans_obj ha (eq_trans_obj hb (eq_trans_obj hc hd)))))
    have hs := Derives.impE (weak0 (Z2163.shiftedSmash q X)) hnX
    have hs1 := binary_congr_right .mul (smashT q C1) _ _ (Derives.andR (Derives.andR hP))
    have hs2 := eq_symm_object (weak0 (mulAssoc_at (smashT q C1) C2 X) : Derives Δ _)
    have hs3 := binary_congr_left .mul _ _ X (weak0 (mulComm_at (smashT q C1) C2) : Derives Δ _)
    have hs4 : Derives Δ (mulAssocF C2 (smashT q C1) X) := weak0 (mulAssoc_at _ _ _)
    have hs5 := binary_congr_right .mul C2 _ _ (eq_symm_object he)
    have hShape := eq_trans_obj (smashOne_congr _ _ he)
      (eq_trans_obj hs (eq_trans_obj hs1 (eq_trans_obj hs2 (eq_trans_obj hs3 (eq_trans_obj hs4 hs5)))))
    exact Derives.andI hPosY (Derives.andI hLenY hShape)

def rectangleO : OpenFormula 2 :=
  let X := smashT (.var 1) (.var 0)
  .and (.le C1 X)
    (.and (.eq (lenT X) (succT (mulT (lenT (.var 1)) (lenT (.var 0)))))
      (.eq (smashT X C1) (mulT C2 X)))
theorem rectangle_sub {n m : Nat} (s : Sub n m) (q y : Term n) :
    subst s (rectangleF q y) = rectangleF (substTerm s q) (substTerm s y) := by
  simp only [rectangleF,subst,smashT,mulT,subst_binary,subst_const_one,subst_c2,subst_succT,subst_lenT]
theorem rectangle_paid : Derives [] (.all (embedOpen rectangleO)) := by
  have hE : embedOpen rectangleO = rectangleF (.var 1 : Term 2) (.var 0) := rfl
  refine Derives.impE (Derives.impE (Derives.ax (Ax.induction rectangleO)) ?_) ?_
  · unfold pindBase instanceOf; rw [hE,rectangle_sub]; exact rectangle_base _
  · apply Derives.allI
    unfold pindParent; rw [hE,rectangle_sub]
    simpa only [List.map_nil,substTerm,msT_eq] using rectangle_half (.var 1 : Term 2) (.var 0)
theorem rectangle_at {n : Nat} (q y : Term n) : Derives [] (rectangleF q y) := by
  have h := reopen_first _ rectangle_paid
  change Derives [] (rectangleF (.var 1 : Term 2) (.var 0)) at h
  have hs := Derives.sub (Fin.cases y (fun _=>q)) h
  rw [rectangle_sub] at hs; exact hs

-- The exact R2161 full rectangle cap 2*smash(q,y) accepts every marked
-- intermediate word whose paid length is within the full rectangle+marker.
theorem rectangle_guard {n : Nat} (q y A : Term n) :
    Derives [] (.imp (.le (lenT A) (succT (mulT (lenT q) (lenT y))))
      (strictF A (mulT C2 (smashT q y)))) := by
  apply Derives.impI
  let H := Form.le (lenT A) (succT (mulT (lenT q) (lenT y)))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hr : Derives [H] (rectangleF q y) := weak0 (rectangle_at q y)
  have hl := replace_le_right (eq_symm_object (Derives.andL (Derives.andR hr))) h
  have hs := Derives.impE (weak0 (Z2163.length_fit_smash (smashT q y) A)) hl
  exact strict_transport _ _ _ _ (Derives.eqRefl A) (Derives.andR (Derives.andR hr)) hs

#print axioms shapeCongr
#print axioms shapeOdd
#print axioms shapeHalf
#print axioms allOnesTail_closed
#print axioms allOnesTail_at
#print axioms shapeBit_at
#print axioms allOnesBits_at
#print axioms shapeBits_source
#print axioms markedBits_source
#print axioms payloadBits_source
#print axioms highMarker_source
#print axioms markerPayloadLen
#print axioms markerHighBit
#print axioms markerPayloadBitsEqual
#print axioms historicalMarkedCap
#print axioms oldCommon_to_current
#print axioms oldClockInterface_source
#print axioms mulStrictRight
#print axioms mulCancelPositive
#print axioms smashRect_half
#print axioms smashRect_zero
#print axioms smashOneOne
#print axioms rectangle_half
#print axioms rectangle_paid
#print axioms rectangle_at
#print axioms rectangle_guard
end
end D2178
