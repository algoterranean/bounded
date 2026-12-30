/- Isolated replay-only adapter instance, using extract.py's standard
Nat.size and safe right shift, not a full Mathlib-backed import. -/
namespace ATG.G2044
theorem binaryHalf (a : Nat) (h : a≠0) : a.size=(a/2).size+1 := by
 by_cases ha : a=1
 · subst a;rfl
 · have hp : 0<a/2 := by omega
   have hn : a/2≠0 := by omega
   let k := (a/2).log2
   have hs : 2^k≤a/2 ∧ a/2<2^(k+1) := (Nat.log2_eq_iff hn).mp rfl
   have hA : 2^(k+1)≤a := by rw [Nat.pow_succ];omega
   have hB : a<2^(k+1+1) := by
     rw [Nat.pow_succ]
     omega
   have he : a.log2=k+1 := (Nat.log2_eq_iff h).mpr ⟨hA,hB⟩
   unfold Nat.size
   rw [if_neg h,if_neg hn,he]

theorem binaryUpper (a : Nat) : a<2^a.size := by
 by_cases h:a=0
 · subst a;decide
 · unfold Nat.size;rw [if_neg h]
   exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

def isolatedLaws : NumLaws where
 size0:=rfl
 size1:=rfl
 half:=binaryHalf
 upper:=binaryUpper
 msp:=Nat.shiftRight_eq_div_pow
 smash:=by intros;rfl

#print axioms binaryHalf
#print axioms binaryUpper
#print axioms isolatedLaws
end ATG.G2044
