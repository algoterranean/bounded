import D2178Actual
import R2177RowObject
namespace D2186
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 D2162 D2170 D2178 R2169 R2177
noncomputable section
set_option maxHeartbeats 6000000

-- Exact unchanged R2161 outer syntax, applied to R2177's literal rowCode.
def outerStep : Code 6 := .compose
  (.app R2177.rowLoop ![.var 3,.var 1,.var 2,.var 4,.var 0,.var 5])
def outerLoop : Code 5 := .notation (.compose one) outerStep outerStep (.compose (.var 4))
def packCode : Code 4 := .compose
  (.app outerLoop ![.var 0,.var 1,.var 2,.var 3,mul two (sh (.var 0) (.var 2))])
def args4 {n : Nat} (q b y T : Term n) : Fin 4 → Term n :=
  Fin.cases q (Fin.cases b (Fin.cases y (fun _=>T)))
def packT {n : Nat} (q b y T : Term n) : Term n := .app packCode (args4 q b y T)

-- Canonical equation form of old clock acceptance on the exact typed frame.
-- This is a new presented realization, not a claim that the old list
-- decoder literally has this Code AST. Unique.lean proves its exact
-- standard equivalence to the unchanged historical checkPackedClock.
def frameClock {n : Nat} (q b y T W : Term n) : Term n :=
  mulT (oldEqT W (packT q b y T)) (oldEqT (paidT (mspT q C1) b T) T)

def frameClockCode : Code 5 := .compose (frameClock (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def args5 {n : Nat} (q b y T W : Term n) : Fin 5 → Term n :=
  Fin.cases q (Fin.cases b (Fin.cases y (Fin.cases T (fun _=>W))))
def frameClockT {n : Nat} (q b y T W : Term n) : Term n :=
  .app frameClockCode (args5 q b y T W)

theorem subst_packT {n m : Nat} (s : Sub n m) (q b y T : Term n) :
    substTerm s (packT q b y T) = packT (substTerm s q) (substTerm s b) (substTerm s y) (substTerm s T) := by
  change substTerm s (quaternary packCode q b y T) = _
  exact subst_quaternary s packCode q b y T

theorem frameClockCode_eq {n : Nat} (q b y T W : Term n) :
    Derives [] (.eq (frameClockT q b y T W) (frameClock q b y T W)) := by
  let t : Term 5 := frameClock (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  let s : Sub 5 n := args5 q b y T W
  have hp : substTerm s t = frameClock q b y T W := by
    unfold t frameClock oldEqT paidT
    simp only [mulT,subst_binary,subst_packT,subst_ternary,mspT,subst_const_one,substTerm,s,args5]
    rfl
  have h:=Derives.sub s (Derives.ax (Ax.term t) : Derives [] (embedOpen (termAxiom t)))
  simpa only [List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,hp,frameClockT,frameClockCode,t,s] using h

def frameClockF {n : Nat} (q b y T W : Term n) : Form n :=
  .and (.eq W (packT q b y T)) (.eq (paidT (mspT q C1) b T) T)

theorem frameClock_correct {n : Nat} (q b y T W : Term n) :
    Derives [] (.and (.imp (.eq (frameClock q b y T W) C1) (frameClockF q b y T W))
      (.imp (frameClockF q b y T W) (.eq (frameClock q b y T W) C1))) := by
  let a:=oldEqT W (packT q b y T)
  let z:=oldEqT (paidT (mspT q C1) b T) T
  apply Derives.andI
  · apply Derives.impI
    let H:=Form.eq (frameClock q b y T W) C1
    have h : Derives [H] H := Derives.hyp (by simp)
    have he : Derives [H] (.and (.eq a C1) (.eq z C1)) :=
      boolProduct_one _ _ (weak0 (oldEq_boolean W (packT q b y T)))
        (weak0 (oldEq_boolean (paidT (mspT q C1) b T) T)) h
    exact Derives.andI
      (Derives.impE (Derives.andL (weak0 (oldEq_correct W (packT q b y T)))) (Derives.andL he))
      (Derives.impE (Derives.andL (weak0 (oldEq_correct (paidT (mspT q C1) b T) T))) (Derives.andR he))
  · apply Derives.impI
    let H:=frameClockF q b y T W
    have h : Derives [H] H := Derives.hyp (by simp)
    exact mul_one_intro a z
      (Derives.impE (Derives.andR (weak0 (oldEq_correct W (packT q b y T)))) (Derives.andL h))
      (Derives.impE (Derives.andR (weak0 (oldEq_correct (paidT (mspT q C1) b T) T))) (Derives.andR h))

theorem frameClock_self {n : Nat} (q b y T : Term n) :
    Derives [] (.imp (.eq (paidT (mspT q C1) b T) T)
        (.eq (frameClock q b y T (packT q b y T)) C1)) := by
  apply Derives.impI
  let H:=Form.eq (paidT (mspT q C1) b T) T
  have h : Derives [H] H := Derives.hyp (by simp)
  exact Derives.impE (Derives.andR (weak0 (frameClock_correct q b y T (packT q b y T))))
    (Derives.andI (Derives.eqRefl _) h)

def outputClock {n : Nat} (k : Nat) (r q l a S yTime : Term n) : Term n :=
  packT (clockRowCarrier k r q l) a (clockColCarrier yTime) S

theorem oldFrame_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S yTime : Term m) :
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S))
      (.and (oldClockInterface k r q l a S yTime)
        (.eq (frameClock (clockRowCarrier k r q l) a (clockColCarrier yTime) S
          (outputClock k r q l a S yTime)) C1))) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S)
  have h : Derives [H] H := Derives.hyp (by simp)
  have hi := Derives.impE (weak0 (oldClockInterface_source k hk r q l c P b T a B n L S yTime)) h
  exact Derives.andI hi (Derives.impE (weak0 (frameClock_self (clockRowCarrier k r q l) a
    (clockColCarrier yTime) S)) (Derives.andL hi))

-- Exact common cap arithmetic at the wrapper's actual row and column
-- carriers. It is a proved object formula rather than std multiplication.
theorem rectangle_width_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S yTime : Term m) :
    let u:=clockRowCarrier k r q l
    let y:=clockColCarrier yTime
    let d:=conventionalDegree k r q l
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S))
      (.eq (lenT (smashT u y)) (succT (mulT (succT d) (succT S))))) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S)
  have h : Derives [H] H := Derives.hyp (by simp)
  let u:=clockRowCarrier k r q l
  let y:=clockColCarrier yTime
  let d:=conventionalDegree k r q l
  have hi : Derives [H] (oldClockInterface k r q l a S yTime) :=
    Derives.impE (weak0 (oldClockInterface_source k hk r q l c P b T a B n L S yTime)) h
  have hr : Derives [H] (rectangleF u y) := weak0 (rectangle_at u y)
  have hU : Derives [H] (.eq (lenT u) (succT d)) :=
    Derives.andL (Derives.andR (Derives.andR hi))
  have hY : Derives [H] (.eq (lenT y) (succT S)) :=
    Derives.andL (Derives.andR (Derives.andR (Derives.andR (Derives.andR hi))))
  have hm:=eq_trans_obj (binary_congr_left .mul _ _ (lenT y) hU)
    (binary_congr_right .mul (succT d) _ _ hY)
  exact eq_trans_obj (Derives.andL (Derives.andR hr)) (unary_congr_obj .succ _ _ hm)

theorem oldFrameCode_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S yTime : Term m) :
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S))
      (.eq (frameClockT (clockRowCarrier k r q l) a (clockColCarrier yTime) S
        (outputClock k r q l a S yTime)) C1)) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.eq (lenT yTime) S)
  have h : Derives [H] H := Derives.hyp (by simp)
  have hi := Derives.impE (weak0 (oldFrame_source k hk r q l c P b T a B n L S yTime)) h
  exact eq_trans_obj (weak0 (frameClockCode_eq _ _ _ _ _)) (Derives.andR hi)

#print axioms frameClockCode_eq
#print axioms oldFrameCode_source
#print axioms rectangle_width_source
#print axioms frameClock_correct
#print axioms frameClock_self
#print axioms oldFrame_source
end
end D2186
