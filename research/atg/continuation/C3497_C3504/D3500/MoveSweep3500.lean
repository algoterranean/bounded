import MoveRows3500
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Finite physical left countdown through u positions at arbitrary
-- internal base. This also supports clamp where u<k and the endpoint
-- is the left sentinel (not scanned by these u data transitions).
include P in
theorem leftMovePartial3500(t base:A.α)(r k u:Nat)(hr:r<5)(hk:k<15)(hu:u≤k)
    (hPaid:leP A (A.add t (num M u)) WD.D.T)
    (hBinary:∀j:Nat,0<j→j≤u→∃w:Nat,w<2∧WD.V (num M 0) (A.add base (num M j))=num M w)
    (hf:wf3500 A P WD t 21 (countdownSlot3500 r 0 k) (A.add base (num M u))):
    wf3500 A P WD (A.add t (num M u)) 21 (countdownSlot3500 r 0 (k-u)) base:=by
  induction u generalizing t k with
  | zero=>
    simp only [Nat.sub_zero,show num M 0=A.zero by rfl,(C).add0] at hf ⊢
    exact hf
  | succ u ih=>
    have ht:=paidStep3460 A P t WD.D.T 0 (u+1) (by omega) hPaid
    change ltP A (A.add t A.zero) WD.D.T at ht;rw [(C).add0] at ht
    have hp:A.succ (A.add base (num M u))=A.add base (num M (u+1)):=by rw [numSucc2973 A P,(C).addS]
    obtain ⟨w,hw,hwv⟩:=hBinary (u+1) (by omega) (by omega)
    have h1:=moveMore3500 A P WD t _ _ r 0 k w hr (Or.inl rfl) (by omega) hw ht (Or.inl ⟨rfl,hp⟩) hf hwv
    have htime:A.add (sc M t) (num M u)=A.add t (num M (u+1)):=by rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
    have h2:=ih (sc M t) (k-1) (by omega) (by omega) (htime.symm ▸ hPaid)
      (fun j hj hj'=>hBinary j hj (by omega)) h1
    rw [htime,show k-1-u=k-(u+1) by omega] at h2
    exact h2

-- Finite right countdown, starting at arbitrary internal p and ending
-- p+k. Actual lower walk consumes exactly k binary positions, then
-- marker inspection stays and enters phase23.
include P in
theorem rightMovePartial3500(t p:A.α)(r k:Nat)(hr:r<5)(hk:k<15)
    (hPaid:leP A (A.add t (num M k)) WD.D.T)
    (hBinary:∀j:Nat,j<k→∃w:Nat,w<2∧WD.V (num M 0) (A.add p (num M j))=num M w)
    (hf:wf3500 A P WD t 21 (countdownSlot3500 r 2 k) p):
    wf3500 A P WD (A.add t (num M k)) 21 (countdownSlot3500 r 2 0) (A.add p (num M k)):=by
  induction k generalizing t p with
  | zero=>simp only [show num M 0=A.zero by rfl,(C).add0];exact hf
  | succ k ih=>
    have ht:=paidStep3460 A P t WD.D.T 0 (k+1) (by omega) hPaid
    change ltP A (A.add t A.zero) WD.D.T at ht;rw [(C).add0] at ht
    obtain ⟨w,hw,hwv⟩:=hBinary 0 (by omega)
    change WD.V (num M 0) (A.add p A.zero)=num M w at hwv
    rw [(C).add0] at hwv
    have h1:=moveMore3500 A P WD t p (A.succ p) r 2 (k+1) w hr (Or.inr rfl) (by omega) hw ht (Or.inr ⟨rfl,rfl⟩) hf hwv
    have htime:A.add (sc M t) (num M k)=A.add t (num M (k+1)):=by rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
    have hbin:∀j:Nat,j<k→∃w:Nat,w<2∧WD.V (num M 0) (A.add (A.succ p) (num M j))=num M w:=by
      intro j hj
      rw [succ_add A C,←(C).addS,←numSucc2973 A P]
      exact hBinary (j+1) (by omega)
    have h2:=ih (sc M t) (A.succ p) (by omega) (htime.symm ▸ hPaid) hbin (by simpa only [Nat.add_sub_cancel] using h1)
    rw [htime,succ_add A C,←(C).addS,←numSucc2973 A P] at h2
    exact h2

-- Actual phase22 finite rightward skip after left clamp, identical
-- residue countdown but authentic clamp transition family.
include P in
theorem clampSkip3500(t p:A.α)(r k:Nat)(hr:r<5)(hk:k<15)
    (hPaid:leP A (A.add t (num M (k+1))) WD.D.T)
    (hLegal:∀x,leP A x WD.D.T→∃w:Nat,w<3∧WD.V (num M 0) x=num M w)
    (hf:wf3500 A P WD t 22 (15*r+k) p):
    wf3500 A P WD (A.add t (num M (k+1))) 23 r (A.add p (num M k)):=by
  induction k generalizing t p with
  | zero=>
    have ht:=paidStep3460 A P t WD.D.T 0 1 (by decide) hPaid
    change ltP A (A.add t A.zero) WD.D.T at ht;rw [(C).add0] at ht
    obtain ⟨w,hw,hW⟩:=wLegal3500 A P WD t p 22 (15*r+0) hf hLegal
    have h:=clampEnd3500 A P WD t p r w hr hw ht hf hW
    rw [show num M 0=A.zero by rfl,(C).add0,addTimeSucc3460 A P t 0]
    change wf3500 A P WD (sc M (A.add t A.zero)) 23 r p
    rw [(C).add0];exact h
  | succ k ih=>
    have ht:=paidStep3460 A P t WD.D.T 0 (k+1+1) (by omega) hPaid
    change ltP A (A.add t A.zero) WD.D.T at ht;rw [(C).add0] at ht
    obtain ⟨w,hw,hW⟩:=wLegal3500 A P WD t p 22 (15*r+(k+1)) hf hLegal
    have h1:=clampMore3500 A P WD t p r (k+1) w hr (by omega) hw ht hf hW
    have hb:leP A (A.add (sc M t) (num M (k+1))) WD.D.T:=by
      rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P];exact hPaid
    have h2:=ih (sc M t) (A.succ p) (by omega) hb (by simpa only [Nat.add_sub_cancel] using h1)
    rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P,succ_add A C,←(C).addS,←numSucc2973 A P] at h2
    exact h2
#print axioms leftMovePartial3500
#print axioms rightMovePartial3500
#print axioms clampSkip3500
end ATG.PAResearch.D3500
