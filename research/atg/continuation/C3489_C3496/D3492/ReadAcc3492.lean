import ReadLow3484
import ChoosePhysical3444
namespace ATG.PAResearch.D3492
open ATG.PAResearch.D3364 ATG.PAResearch.D3444 ATG.PAResearch.D3484
def prefixAcc3492(w:Nat→Nat):Nat→Nat
 | 0=>0
 | j+1=>3*prefixAcc3492 w j+w j
def slotAt3492(j r:Nat):Nat:=if j<5 then (3^j-1)/2+r else r

-- Fixed finite read controls. The accumulator is the five ternary
-- trits in source order, never a model-internal unbounded stack.
theorem prefixAccBound3492(w:Nat→Nat)(hw:∀j,j<5→w j<3):
    ∀j,j≤5→prefixAcc3492 w j<3^j:=by
  intro j;induction j with
  | zero=>simp [prefixAcc3492]
  | succ j ih=>
    intro h
    have hh:=ih (by omega)
    have h0:=hw j (by omega)
    rw [prefixAcc3492,pow_succ];omega

theorem slotAtBound3492(j a:Nat)(hj:j<5)(ha:a<3^j):
    slotAt3492 j a<121:=by
  interval_cases j <;> simp [slotAt3492] at * <;> omega

theorem slotRead3492(j a:Nat)(hj:j<5)(ha:a<3^j):
    readSlot3364 (slotAt3492 j a)=(j,a):=by
  interval_cases j <;> simp [slotAt3492,readSlot3364] at * <;> split_ifs <;> simp_all <;> omega

theorem slotNext3492(j a z:Nat)(hj:j<5)(ha:a<3^j)(hz:z<3):
    lowNextSlot3484 (slotAt3492 j a) z=slotAt3492 (j+1) (3*a+z):=by
  unfold lowNextSlot3484
  rw [slotRead3492 j a hj ha]
  simp only
  unfold slotAt3492
  have h:j+1<5↔j<4:=by omega
  by_cases hc:j<4 <;> simp [hc,h, Nat.add_assoc]

theorem accFive3492(w:Nat→Nat):
    prefixAcc3492 w 5=accFive3444 (w 0) (w 1) (w 2) (w 3) (w 4):=by
  simp [prefixAcc3492,accFive3444];omega
#print axioms prefixAccBound3492
#print axioms slotAtBound3492
#print axioms slotRead3492
#print axioms slotNext3492
#print axioms accFive3492
end ATG.PAResearch.D3492
