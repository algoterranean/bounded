import ActualSketch2730
namespace D2730
open D2562 D2626 D2722
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false

theorem high_bit_zero (a r : Nat) (h : a<2^r) : bitAt a r=0 := by
  have ht := Nat.testBit_lt_two_pow h
  have hzero : (0:Nat).testBit 0=false := rfl
  have he := bitAt_eq_of_test (ht.trans hzero.symm)
  exact he

theorem original_future_zero (n g c x j r : Nat)
    (hj : j≤g.size) (hr : n.size+j≤r) :
    bitAt (gateState n g c x j) r=0 :=
  high_bit_zero _ _ ((partial_width n g c x j hj).trans_le
    (Nat.pow_le_pow_right (by decide) hr))

theorem original_high_input_zero (n g c x j ℓ r : Nat)
    (hj : j≤g.size) (hl : ℓ≤r) (hr : r<n.size) (hx : x<2^ℓ) :
    bitAt (gateState n g c x j) r=0 := by
  rw [gate_old_bit n g c x 0 j r (by omega) hj (by omega),seed_exact,
    Nat.mod_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact high_bit_zero _ _ (hx.trans_le (Nat.pow_le_pow_right (by decide) hl))

-- Constant true/false are l+1 and l+2, and every old earlier gate
-- has its reduced wire l+3+(old-n). Forward/malformed references
-- go to the actual false wire, not to unspecified oracle behavior.
def remap (N ℓ j r : Nat) : Nat :=
  if r<ℓ then r
  else if N≤r ∧ r<N+j then ℓ+3+(r-N)
  else ℓ+2

theorem remap_legal (N ℓ j r : Nat) (h : ℓ≤N) :
    remap N ℓ j r < ℓ+3+j := by
  unfold remap
  split
  · omega
  · split
    · omega
    · omega

-- Specification valuation of restricted circuit, including its three
-- actual constant-construction gates.  The gate recurrence below
-- establishes the reduced DAG has exactly this valuation.
def restrictVal (n g c x j ℓ i : Nat) : Nat :=
  if i<ℓ then bitAt x i
  else if i=ℓ then 1-bitAt x 0
  else if i=ℓ+1 then 1
  else if i<ℓ+3 then 0
  else bitAt (gateState n g c x j) (n.size+(i-(ℓ+3)))

theorem remap_exact (n g c x j ℓ r : Nat)
    (hj : j≤g.size) (hℓ : ℓ≤n.size) (hx : x<2^ℓ) :
    restrictVal n g c x j ℓ (remap n.size ℓ j r)=
      bitAt (gateState n g c x j) r := by
  unfold remap
  split
  · rename_i hr
    unfold restrictVal
    rw [if_pos hr,gate_old_bit n g c x 0 j r (by omega) hj (by omega),
      seed_exact,Nat.mod_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hℓ))]
  · rename_i hr
    split
    · rename_i hh
      unfold restrictVal
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega)]
      have he : n.size+(ℓ+3+(r-n.size)-(ℓ+3))=r := by omega
      rw [he]
    · rename_i hh
      unfold restrictVal
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      by_cases hlt:r<n.size
      · exact (original_high_input_zero n g c x j ℓ r hj (by omega) hlt hx).symm
      · exact (original_future_zero n g c x j r hj (by omega)).symm

theorem reduced_gate_exact (n g c x j ℓ : Nat)
    (hj : j<g.size) (hℓ : ℓ≤n.size) (hx : x<2^ℓ) :
    let a := wireIndex (n.size+g.size).size c (2*j)
    let b := wireIndex (n.size+g.size).size c (2*j+1)
    restrictVal n g c x (j+1) ℓ (ℓ+3+j) =
      if restrictVal n g c x j ℓ (remap n.size ℓ j a) *
         restrictVal n g c x j ℓ (remap n.size ℓ j b)=0 then 1 else 0 := by
  dsimp only
  unfold restrictVal at *
  -- Refold previous state values so the exact remapping theorem applies.
  change (if ℓ+3+j<ℓ then bitAt x (ℓ+3+j)
    else if ℓ+3+j=ℓ then 1-bitAt x 0
    else if ℓ+3+j=ℓ+1 then 1 else if ℓ+3+j<ℓ+3 then 0
    else bitAt (gateState n g c x (j+1)) (n.size+(ℓ+3+j-(ℓ+3)))) = _
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show ℓ+3+j-(ℓ+3)=j by omega]
  rw [gate_wire_semantics n g c x j (n.size+j) hj (by omega),if_pos rfl]
  change _ = if restrictVal n g c x j ℓ (remap n.size ℓ j (wireIndex (n.size+g.size).size c (2*j))) *
    restrictVal n g c x j ℓ (remap n.size ℓ j (wireIndex (n.size+g.size).size c (2*j+1)))=0 then 1 else 0
  rw [remap_exact _ _ _ _ _ _ _ hj.le hℓ hx,remap_exact _ _ _ _ _ _ _ hj.le hℓ hx]
  rfl

theorem reduced_previous (n g c x j ℓ i : Nat)
    (hj : j<g.size) (hi : i<ℓ+3+j) :
    restrictVal n g c x (j+1) ℓ i=restrictVal n g c x j ℓ i := by
  unfold restrictVal
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact gate_old_bit n g c x j (j+1) (n.size+(i-(ℓ+3))) (by omega)
            (by omega) (by omega)

theorem reduced_last (n g c x ℓ : Nat) (hg : 0<g.size) :
    restrictVal n g c x g.size ℓ (ℓ+3+g.size-1) =
      output n g c x := by
  unfold restrictVal output
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

#print axioms reduced_previous
#print axioms reduced_last
#print axioms original_future_zero
#print axioms original_high_input_zero
#print axioms remap_legal
#print axioms remap_exact
#print axioms reduced_gate_exact
end
end D2730
