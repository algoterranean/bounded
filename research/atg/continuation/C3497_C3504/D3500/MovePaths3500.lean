import MoveSweep3500
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Genuine phase21 left-path post-clear, when adjacent target marker
-- exists, with finite 14 binary cells, exact target set and rewind.
include P in
theorem actualMoveLeft3500(t base pred:A.α)(r:Nat)(hr:r<5)
    (hPaid:leP A (A.add t (num M 16)) WD.D.T)
    (hBinary:∀j:Nat,0<j→j≤14→∃w:Nat,w<2∧WD.V (num M 0) (A.add base (num M j))=num M w)
    (hf:wf3500 A P WD t 21 (countdownSlot3500 r 0 14) (A.add base (num M 14)))
    (hMark:WD.V (num M 0) base=A.zero)(hp:A.succ pred=base):
    wf3500 A P (patchData3500 A P WD base (num M 1)) (A.add t (num M 16)) 25 r pred:=by
  have h14:leP A (A.add t (num M 14)) WD.D.T:=lt_le A _ _ (paidStep3460 A P t WD.D.T 14 16 (by decide) hPaid)
  have f1:=leftMovePartial3500 A P WD t base r 14 14 hr (by decide) (by decide) h14 hBinary hf
  have f2:=moveEnd3500 A P WD (A.add t (num M 14)) base r 0 0 hr (Or.inl rfl) (by decide) (paidStep3460 A P t WD.D.T 14 16 (by decide) hPaid) f1 hMark
  rw [←addTimeSucc3460 A P t 14] at f2
  have f3:=actualMarkSet3500 A P WD (A.add t (num M 15)) base pred r hr (paidStep3460 A P t WD.D.T 15 16 (by decide) hPaid) hp f2 hMark
  rwa [←addTimeSucc3460 A P t 15] at f3

include P in
theorem actualMoveRight3500(t p base pred:A.α)(r:Nat)(hr:r<5)
    (hb:A.add p (num M 14)=base)
    (hPaid:leP A (A.add t (num M 16)) WD.D.T)
    (hBinary:∀j:Nat,j<14→∃w:Nat,w<2∧WD.V (num M 0) (A.add p (num M j))=num M w)
    (hf:wf3500 A P WD t 21 (countdownSlot3500 r 2 14) p)
    (hMark:WD.V (num M 0) base=A.zero)(hp:A.succ pred=base):
    wf3500 A P (patchData3500 A P WD base (num M 1)) (A.add t (num M 16)) 25 r pred:=by
  have h14:leP A (A.add t (num M 14)) WD.D.T:=lt_le A _ _ (paidStep3460 A P t WD.D.T 14 16 (by decide) hPaid)
  have f1:=rightMovePartial3500 A P WD t p r 14 hr (by decide) h14 hBinary hf
  rw [hb] at f1
  have f2:=moveEnd3500 A P WD (A.add t (num M 14)) base r 2 0 hr (Or.inr rfl) (by decide) (paidStep3460 A P t WD.D.T 14 16 (by decide) hPaid) f1 hMark
  rw [←addTimeSucc3460 A P t 14] at f2
  have f3:=actualMarkSet3500 A P WD (A.add t (num M 15)) base pred r hr (paidStep3460 A P t WD.D.T 15 16 (by decide) hPaid) hp f2 hMark
  rwa [←addTimeSucc3460 A P t 15] at f3

-- Genuine first-column clamp path. After clearing its own marker,
-- left move meets origin sentinel and turns right; reaches same
-- actual marker via phase22, writes it, and rewinds left.
include P in
theorem actualClampPath3500(t:A.α)(r:Nat)(hr:r<5)
    (hPaid:leP A (A.add t (num M (2*(3*r+2)+3))) WD.D.T)
    (hLegal:∀x,leP A x WD.D.T→∃w:Nat,w<3∧WD.V (num M 0) x=num M w)
    (hBinary:∀j:Nat,0<j→j≤3*r+2→∃w:Nat,w<2∧WD.V (num M 0) (num M j)=num M w)
    (hf:wf3500 A P WD t 21 (countdownSlot3500 r 0 14) (num M (3*r+2)))
    (hLeft:WD.V (num M 0) A.zero=num M 2)
    (hMark:WD.V (num M 0) (num M (3*r+3))=A.zero):
    wf3500 A P (patchData3500 A P WD (num M (3*r+3)) (num M 1))
      (A.add t (num M (2*(3*r+2)+3))) 25 r (num M (3*r+2)):=by
  let u:=3*r+2
  have hu:u≤14:=by dsimp [u];omega
  have hp:∀j:Nat,j<2*u+3→ltP A (A.add t (num M j)) WD.D.T:=fun j hj=>paidStep3460 A P t WD.D.T j (2*u+3) hj hPaid
  have h0:leP A (A.add t (num M u)) WD.D.T:=lt_le A _ _ (hp u (by omega))
  have f0:wf3500 A P WD t 21 (countdownSlot3500 r 0 14) (A.add A.zero (num M u)):=by rw [zero_add A C];exact hf
  have hb:∀j:Nat,0<j→j≤u→∃w:Nat,w<2∧WD.V (num M 0) (A.add A.zero (num M j))=num M w:=by
    intro j hj hj';rw [zero_add A C];exact hBinary j hj hj'
  have f1:=leftMovePartial3500 A P WD t A.zero r 14 u hr (by decide) hu h0 hb f0
  have f2:=moveClamp3500 A P WD (A.add t (num M u)) A.zero r (14-u) hr (by omega) (hp u (by omega)) f1 hLeft
  rw [←addTimeSucc3460 A P t u] at f2
  have htime:A.add (A.add t (num M (u+1))) (num M (u+1))=A.add t (num M (2*u+2)):=by
    rw [add_assoc A C,←numAdd2973 A P];congr 2;omega
  have hBudget:leP A (A.add (A.add t (num M (u+1))) (num M (u+1))) WD.D.T:=by rw [htime];exact lt_le A _ _ (hp _ (by omega))
  have f3:=clampSkip3500 A P WD (A.add t (num M (u+1))) (A.succ A.zero) r u hr (by omega) hBudget hLegal f2
  have hpos:A.add (A.succ A.zero) (num M u)=num M (u+1):=by rw [succ_add A C,zero_add A C];exact (numSucc2973 A P u).symm
  rw [htime,hpos] at f3
  have hpre:A.succ (num M u)=num M (u+1):=(numSucc2973 A P u).symm
  have f4:=actualMarkSet3500 A P WD (A.add t (num M (2*u+2))) (num M (u+1)) (num M u) r hr (hp _ (by omega)) hpre f3 hMark
  rw [←addTimeSucc3460 A P t (2*u+2)] at f4
  exact f4
#print axioms actualMoveLeft3500
#print axioms actualMoveRight3500
#print axioms actualClampPath3500
end ATG.PAResearch.D3500
