import FormedReceipt
namespace ATG.G2036
open ATG.BinaryPVFormation
noncomputable section

theorem bit0_exact (a : Nat) : evalCode bit0Code (fun _=>a)=a%2 := by
 unfold bit0Code
 rw [evalCode,recValue]
 by_cases h:a=0
 · subst a
   simp [dif_pos,capValue,C0,C1,succT,evalCode,evalTerm]
 · simp only [dif_neg h]
   by_cases h2:a%2=0
   · simp [h2,capValue,C0,C1,succT,evalCode,evalTerm]
   · have he:a%2=1:=by omega
     simp [h2,he,capValue,C0,C1,succT,evalCode,evalTerm]

theorem zcheck_exact (a : Nat) : evalCode zcheckCode (fun _=>a)=(if a=0 then 1 else 0) := by
 unfold zcheckCode
 rw [evalCode,recValue]
 by_cases h:a=0
 · subst a
   simp [dif_pos,capValue,C0,C1,succT,evalCode,evalTerm]
 · simp only [dif_neg h];split <;> simp [capValue,C0,C1,succT,evalCode,evalTerm]

theorem bit_exact {n : Nat} (a i : Term n) (x : Args n) :
 evalTerm (bitT a i) x = ATG.BinaryPVCut.msp (evalTerm a x) (evalTerm i x) % 2 := by
 change evalCode bit0Code (fun _=>ATG.BinaryPVCut.msp (evalTerm a x) (evalTerm i x))=_
 exact bit0_exact _

theorem neg_exact {n : Nat} (a : Term n) (x : Args n) :
 evalTerm (negT a) x = (evalTerm a x+1)%2 := by
 change evalCode bit0Code (fun _=>evalTerm a x+1)=_
 exact bit0_exact _

theorem xor_exact {n : Nat} (a b : Term n) (x : Args n) :
 evalTerm (xorT a b) x = (evalTerm a x + evalTerm b x)%2 := by
 change evalCode bit0Code (fun _=>evalTerm a x+evalTerm b x)=_
 exact bit0_exact _

theorem or_exact {n : Nat} (a b : Term n) (x : Args n)
 (ha : evalTerm a x≤1) (hb : evalTerm b x≤1) :
 evalTerm (orT a b) x = max (evalTerm a x) (evalTerm b x) := by
 unfold orT
 rw [xor_exact,xor_exact]
 change ((evalTerm a x + evalTerm b x)%2 + evalTerm a x * evalTerm b x)%2 = _
 have hA : evalTerm a x=0 ∨ evalTerm a x=1 := by omega
 have hB : evalTerm b x=0 ∨ evalTerm b x=1 := by omega
 rcases hA with h|h <;> rcases hB with k|k <;> simp [h,k]

theorem eqbit_exact {n : Nat} (a b : Term n) (x : Args n)
 (ha : evalTerm a x≤1) (hb : evalTerm b x≤1) :
 evalTerm (eqBitT a b) x = (if evalTerm a x=evalTerm b x then 1 else 0) := by
 unfold eqBitT;rw [neg_exact,xor_exact]
 have hA : evalTerm a x=0 ∨ evalTerm a x=1 := by omega
 have hB : evalTerm b x=0 ∨ evalTerm b x=1 := by omega
 rcases hA with h|h <;> rcases hB with k|k <;> simp [h,k]

#print axioms bit0_exact
#print axioms zcheck_exact
#print axioms bit_exact
#print axioms neg_exact
#print axioms xor_exact
#print axioms or_exact
#print axioms eqbit_exact
end
end ATG.G2036
