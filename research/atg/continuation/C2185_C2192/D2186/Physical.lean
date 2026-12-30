import Frame
import Cut
import R2185Actual
namespace D2186
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 D2162 D2170 D2178 R2169 R2177
noncomputable section
set_option maxHeartbeats 6000000

-- Explicit paid carrier extracted from genuine represented trace. No
-- unary degree or time word is synthesized from a binary magnitude alone.
def physicalTimeCarrier {n : Nat} (Z S : Term n) : Term n := Z2187.cutAt Z S
def physicalClock {n : Nat} (k : Nat) (r q l a S Z : Term n) : Term n :=
  outputClock k r q l a S (physicalTimeCarrier Z S)
theorem physicalClock_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S Z : Term m) :
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z)))
      (.eq (frameClockT (clockRowCarrier k r q l) a
        (clockColCarrier (physicalTimeCarrier Z S)) S
        (physicalClock k r q l a S Z)) C1)) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hcut : Derives [H] (.eq (lenT (physicalTimeCarrier Z S)) S) :=
    Derives.impE (weak0 (Z2187.paidBirthCarrier Z S)) (Derives.andR h)
  exact Derives.impE (weak0 (oldFrameCode_source k hk r q l c P b T a B n L S
    (physicalTimeCarrier Z S))) (Derives.andI (Derives.andL h) hcut)

theorem physicalRectangle_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S Z : Term m) :
    let u:=clockRowCarrier k r q l
    let y:=clockColCarrier (physicalTimeCarrier Z S)
    let d:=conventionalDegree k r q l
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z)))
      (.eq (lenT (smashT u y)) (succT (mulT (succT d) (succT S))))) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z))
  have h : Derives [H] H := Derives.hyp (by simp)
  have hcut : Derives [H] (.eq (lenT (physicalTimeCarrier Z S)) S) :=
    Derives.impE (weak0 (Z2187.paidBirthCarrier Z S)) (Derives.andR h)
  exact Derives.impE (weak0 (rectangle_width_source k hk r q l c P b T a B n L S
    (physicalTimeCarrier Z S))) (Derives.andI (Derives.andL h) hcut)
theorem exactPackIdentity : packCode=R2185Pack.packCode := rfl

theorem exactPhysicalPacket_source {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S Z : Term m) :
    let u:=clockRowCarrier k r q l
    let y:=clockColCarrier (physicalTimeCarrier Z S)
    let d:=conventionalDegree k r q l
    let W:=physicalClock k r q l a S Z
    Derives [] (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z)))
      (.and (.eq (frameClockT u a y S W) C1)
        (.and (.not (.eq W C0))
          (.and (.eq (lenT W) (succT (mulT (succT d) (succT S))))
            (.eq (mspT W (mulT (lenT u) (lenT y))) C1))))) := by
  apply Derives.impI
  let H:=Form.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z))
  have h : Derives [H] H := Derives.hyp (by simp)
  let u:=clockRowCarrier k r q l
  let y:=clockColCarrier (physicalTimeCarrier Z S)
  let W:=physicalClock k r q l a S Z
  let d:=conventionalDegree k r q l
  have hpass := Derives.impE (weak0 (physicalClock_source k hk r q l c P b T a B n L S Z)) h
  have hr := Derives.impE (weak0 (physicalRectangle_source k hk r q l c P b T a B n L S Z)) h
  have hlen : Derives [H] (.and (.not (.eq W C0))
      (.eq (lenT W) (R2185.outerSize u y))) := weak0 (R2185Pack.pack_length u a y S)
  have hmark : Derives [H] (.eq (mspT W (mulT (lenT u) (lenT y))) C1) :=
    weak0 (R2185Pack.pack_marker u a y S)
  have hrect : Derives [H] (rectangleF u y) := weak0 (rectangle_at u y)
  have hprod : Derives [H] (.eq (lenT W) (succT (mulT (succT d) (succT S)))) :=
    eq_trans_obj (Derives.andR hlen)
      (eq_trans_obj (eq_symm_object (Derives.andL (Derives.andR hrect))) hr)
  exact Derives.andI hpass (Derives.andI (Derives.andL hlen) (Derives.andI hprod hmark))

theorem archivePhysicalClock {m : Nat} (k : Nat) (hk : 0<k)
    (r q l c P b T a B n L S Z : Term m) :
    Archived.PrintedProvable (Archived.closeAll
      (.imp (.and (oldWrapHead k r q l c P b T a B n L S) (.le S (lenT Z)))
        (.eq (frameClockT (clockRowCarrier k r q l) a
          (clockColCarrier (physicalTimeCarrier Z S)) S
          (physicalClock k r q l a S Z)) C1))) :=
  exact_archived_transfer _ (physicalClock_source k hk r q l c P b T a B n L S Z)

#print axioms archivePhysicalClock
#print axioms exactPackIdentity
#print axioms exactPhysicalPacket_source
#print axioms physicalClock_source
#print axioms physicalRectangle_source
end
end D2186
