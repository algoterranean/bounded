/- This file is ONLY appended to the isolated Std replay after extract.py:
   its Nat.size is the explicit ordinary binary-log adapter. -/
namespace ATG.G2036Replay
theorem msp_adapter (a i : Nat) :
 ATG.BinaryPVCut.msp a i = a/2^i := Nat.shiftRight_eq_div_pow a i

theorem size_interval (a : Nat) : a < 2^a.size ∧ (a≠0→2^(a.size-1)≤a) := by
 by_cases h:a=0
 · subst a; decide
 · unfold Nat.size; rw [if_neg h]
   constructor
   · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
   · intro _
     have hh:2^a.log2≤a := ((Nat.log2_eq_iff h).mp rfl).1
     simpa using hh

#print axioms msp_adapter
#print axioms size_interval
end ATG.G2036Replay
