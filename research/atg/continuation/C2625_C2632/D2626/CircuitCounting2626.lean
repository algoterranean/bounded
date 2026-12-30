import PaidPrefix2626
import Mathlib.Data.Fintype.Card
namespace D2626
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms D2562
noncomputable section
set_option maxHeartbeats 1000000

def codeBits (n g:Nat):Nat:=2*g.size*(n.size+g.size).size
def codeCap (n g:Nat):Nat:=2^(codeBits n g)

-- The actual packed generator ranges over even malformed fixed-width
-- codes, which only makes its image larger. Thus the count applies
-- a fortiori to the legal circuits.
theorem actual_missing_prefix (t n g:Nat)(h:codeBits n g < t.size):
    ∃ y < 2^t.size,∀ c < codeCap n g,evalCode prefixCode ![t,n,g,c]≠y:=by
  classical
  let f:Fin (codeCap n g)→Fin (2^t.size):=fun c=>
    ⟨evalCode prefixCode ![t,n,g,c],(literal_prefix t n g c).1⟩
  have H:¬Function.Surjective f:=by
    intro hs
    have H:=Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at H
    have hh:2^(codeBits n g)<2^t.size:=Nat.pow_lt_pow_right (by decide) h
    exact Nat.not_le_of_gt hh H
  unfold Function.Surjective at H
  push_neg at H
  obtain ⟨y,h⟩:=H
  refine ⟨y,y.isLt,?_⟩
  intro c hc he
  exact h ⟨c,hc⟩ (Fin.ext he)

-- A full coordinate cut closed under all polynomial BIT LENGTH
-- sequences contains an arbitrary selected missing prefix; no FP
-- selector is claimed. The genuine ROOT2431 hull allows only
-- polynomial MAGNITUDE advice and cannot use this inference.
theorem coordinate_selector (t n g:Nat→Nat)(h:∀ m,codeBits (n m) (g m)<(t m).size)
    (k:Nat)(paid:∀ m,(t m).size≤(m+2)^k):
    ∃ y:Nat→Nat,(∀ m,(y m).size≤(m+2)^k) ∧
      ∀ m c,c<codeCap (n m) (g m)→evalCode prefixCode ![t m,n m,g m,c]≠y m:=by
  classical
  choose y hy hb using fun m=>actual_missing_prefix (t m) (n m) (g m) (h m)
  exact ⟨y,fun m=>(Nat.size_le.mpr (hy m)).trans (paid m),hb⟩

-- Correct circuit semantics for the actual marked gate state:
-- all earlier wires persist, and the new wire equals NAND of the
-- two indexed previous-state wires. Fixed metadata width is logarithmic.
theorem partial_width (n g c x j:Nat)(hj:j≤g.size):
    gateState n g c x j<2^(n.size+j):=by
  induction j with
  | zero=>rw [seed_exact,Nat.add_zero];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ j ih=>
    have ha:=ih (by omega)
    rw [state_succ,nextGate,Nat.min_eq_right (by omega)]
    have hb:nand (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j))
      (wireIndex (n.size+g.size).size c (2*j+1))≤1:=by unfold nand;split <;>omega
    have hm:=Nat.mul_le_mul_right (2^(n.size+j)) hb
    rw [Nat.one_mul] at hm
    have H:gateState n g c x j+nand (gateState n g c x j)
      (wireIndex (n.size+g.size).size c (2*j))
      (wireIndex (n.size+g.size).size c (2*j+1))*2^(n.size+j)<2^(n.size+(j+1)):=by
      rw [show n.size+(j+1)=(n.size+j)+1 by omega,pow_succ]
      omega
    rw [Nat.mod_eq_of_lt (H.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact H

theorem gate_wire_semantics (n g c x j i:Nat)(hj:j<g.size)(hi:i≤n.size+j):
    bitAt (gateState n g c x (j+1)) i=
      if i=n.size+j then
        nand (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j))
          (wireIndex (n.size+g.size).size c (2*j+1))
      else bitAt (gateState n g c x j) i:=by
  have ha:=partial_width n g c x j hj.le
  rw [state_succ,nextGate,Nat.min_eq_right (by omega)]
  have hb:nand (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j))
    (wireIndex (n.size+g.size).size c (2*j+1))≤1:=by unfold nand;split <;>omega
  have hm:=Nat.mul_le_mul_right (2^(n.size+j)) hb
  rw [Nat.one_mul] at hm
  have H:gateState n g c x j+nand (gateState n g c x j)
    (wireIndex (n.size+g.size).size c (2*j))
    (wireIndex (n.size+g.size).size c (2*j+1))*2^(n.size+j)<2^(n.size+(j+1)):=by
    rw [show n.size+(j+1)=(n.size+j)+1 by omega,pow_succ];omega
  rw [Nat.mod_eq_of_lt (H.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact append_bit _ _ _ _ ha hb hi

#print axioms actual_missing_prefix
#print axioms coordinate_selector
#print axioms partial_width
#print axioms gate_wire_semantics
end
end D2626
