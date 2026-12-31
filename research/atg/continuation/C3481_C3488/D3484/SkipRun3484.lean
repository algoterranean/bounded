import ReadRows3484
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.A3369
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact u+1 native skip rows at arbitrary internal position; u is a
-- finite dispatcher residue, not an external tape length. Ends at the
-- real phase10 marker inspection.
include P in
theorem skipRun3484(t p:A.α)(r u:Nat)(hr:r<121)(hu:u<15)
    (hPaid:leP A (A.add t (num M (u+1))) D.T)
    (hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w)
    (hf:scanFrame3484 A P D t 9 (15*r+u) p):
    scanFrame3484 A P D (A.add t (num M (u+1))) 10 r (A.add p (num M u)):=by
  induction u generalizing t p with
  | zero=>
    have ht:=paidStep3460 A P t D.T 0 1 (by decide) hPaid
    change ltP A (A.add t A.zero) D.T at ht
    rw [(C).add0] at ht
    obtain ⟨w,hw,hW⟩:=scanLegal3484 A P D t p 9 (15*r+0) hf hLegal
    obtain h:=skipReadEnd3484 A P D t p r w hr hw ht hf hW
    rw [show num M 0=A.zero by rfl,(C).add0,addTimeSucc3460 A P t 0]
    change scanFrame3484 A P D (sc M (A.add t A.zero)) 10 r p
    rw [(C).add0];exact h
  | succ u ih=>
    have ht:=paidStep3460 A P t D.T 0 (u+1+1) (by omega) hPaid
    change ltP A (A.add t A.zero) D.T at ht
    rw [(C).add0] at ht
    obtain ⟨w,hw,hW⟩:=scanLegal3484 A P D t p 9 (15*r+(u+1)) hf hLegal
    have h1:=skipReadMore3484 A P D t p r (u+1) w hr (by omega) hw ht hf hW
    have hp:leP A (A.add (sc M t) (num M (u+1))) D.T:=by
      rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
      exact hPaid
    have h2:=ih (sc M t) (A.succ p) (by omega) hp (by simpa only [Nat.add_sub_cancel] using h1)
    rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P,succ_add A C,←(C).addS,←numSucc2973 A P] at h2
    exact h2

include P in
theorem missAndSkip3484(t p:A.α)(r:Nat)(hr:r<121)
    (hPaid:leP A (A.add t (num M 16)) D.T)
    (hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w)
    (hf:scanFrame3484 A P D t 10 r p)(hMiss:D.V (num M 0) p=A.zero):
    scanFrame3484 A P D (A.add t (num M 16)) 10 r (A.add p (num M 15)):=by
  have ht:=paidStep3460 A P t D.T 0 16 (by decide) hPaid
  change ltP A (A.add t A.zero) D.T at ht
  rw [(C).add0] at ht
  have h1:=markerMiss3484 A P D t p r hr ht hf hMiss
  have hb:leP A (A.add (sc M t) (num M (14+1))) D.T:=by
    rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
    exact hPaid
  have h2:=skipRun3484 A P D (sc M t) (A.succ p) r 14 hr (by decide) hb hLegal h1
  rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P,succ_add A C,←(C).addS,←numSucc2973 A P] at h2
  exact h2

-- From actual origin beginread to inspection of column zero's chosen
-- track marker. Head = 1+3*track+2, elapsed = 3*track+4.
include P in
theorem firstInspection3484(t:A.α)(r:Nat)(hr:r<121)
    (hPaid:leP A (A.add t (num M (3*(readSlot3364 r).1+4))) D.T)
    (hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w)
    (hf:scanFrame3484 A P D t 4 r A.zero)(hLeft:D.V (num M 0) A.zero=num M 2):
    scanFrame3484 A P D (A.add t (num M (3*(readSlot3364 r).1+4))) 10 r
      (gridPos3452 A P A.zero (readSlot3364 r).1 2):=by
  let u:=3*(readSlot3364 r).1+2
  have hu:u<15:=by have h:=readTrack3484 r hr;dsimp [u];omega
  have ht:=paidStep3460 A P t D.T 0 (3*(readSlot3364 r).1+4) (by omega) hPaid
  change ltP A (A.add t A.zero) D.T at ht
  rw [(C).add0] at ht
  have h1:=beginRead3484 A P D t r hr ht hf hLeft
  have htime:A.add (sc M t) (num M (u+1))=A.add t (num M (3*(readSlot3364 r).1+4)):=by
    rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
  have h2:=skipRun3484 A P D (sc M t) (A.succ A.zero) r u hr hu (htime.symm ▸ hPaid) hLegal h1
  rw [htime] at h2
  unfold gridPos3452
  rw [(C).mul0]
  exact h2
#print axioms skipRun3484
#print axioms missAndSkip3484
#print axioms firstInspection3484
end ATG.PAResearch.D3484
