import PaperIMFVHost
import PaperIIIModSyntax

/-! Actual modular one-hot prefix read from full supplied MFV heap
evaluation. The projection copies a rectangular block of bits, not a
modular computation. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax
noncomputable section
set_option maxHeartbeats 1800000

def extractPrefix (q t g : Nat) (Y : Bits) : Bits :=
  mark (List.ofFn fun i : Fin ((t+1)*q)=>Y.getD (2^g+i.val) false)

theorem extractPrefix_length (q t g : Nat) (Y : Bits) :
    (extractPrefix q t g Y).length=(t+1)*q+1 := by simp [extractPrefix,mark]

theorem extractPrefix_bit (q t g : Nat) (Y : Bits) (j k : Nat) (hj:j≤t) (hk:k<q) :
    bitAt (extractPrefix q t g Y) (j*q+k)↔bitAt Y (2^g+j*q+k) := by
  have hb:j*q+k<(t+1)*q := calc
    j*q+k<j*q+q := by omega
    _=(j+1)*q := by ring
    _≤(t+1)*q := Nat.mul_le_mul_right _ (by omega)
  unfold bitAt extractPrefix
  rw [mark_getD_data (by simpa using hb)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hb,Nat.add_assoc]

theorem host_extract_modLocal (q : Nat) (hq:q=2∨q=3) (X : Bits) (t h g : Nat)
    (ht:t≤2^h) (hg:(t+1)*q<2^g) (Y : Bits)
    (hY:HeapEval (2^(3*h+g)) (heapWord (mfvHost q X t h g)) Y) :
    ModLocal q t X (extractPrefix q t g Y) := by
  have hq0:0<q := by omega
  have hread (j k : Nat) (hj:j≤t) (hk:k<q) :
      bitAt (extractPrefix q t g Y) (j*q+k)↔intervalSum X j h 0%q=k :=
    (extractPrefix_bit q t g Y j k hj hk).trans (host_residue_extraction q hq X t h g hg Y hY j k hj hk)
  refine ⟨extractPrefix_length _ _ _ _,?_,?_,?_,?_⟩
  · exact (PaperI.VirtualWordSyntax.marked_bit_view _ _).mpr (Or.inl (by simp [extractPrefix]))
  · have hb:bitAt (extractPrefix q t g Y) (0*q+0) := (hread 0 0 (by omega) hq0).mpr (by simp [intervalSum_zero])
    simpa using hb
  · intro j hj
    exact ⟨intervalSum X j h 0%q,Nat.mod_lt _ hq0,fun z hz=>hread j z hj hz⟩
  · intro i hi a ha b hb hA hB
    have hA':intervalSum X i h 0%q=a := (hread i a hi.le ha).mp hA
    have hB':intervalSum X (i+1) h 0%q=b := (hread (i+1) b (by omega) hb).mp hB
    have hc:=intervalSum_change X i h 0
    have hI:i<2^h := by omega
    simp only [Nat.zero_le,true_and,Nat.zero_add,hI,if_true] at hc
    have hd:prefixBit X (i+1) i=ATGPaperIIITrace.bitNat (X.getD i false) := by
      unfold prefixBit
      simp only [show i < i+1 from by omega,true_and]
      cases hh:X.getD i false <;> decide
    rw [hd] at hc
    rw [hc,Nat.add_mod,hA'] at hB'
    rw [Nat.add_mod a, Nat.mod_eq_of_lt ha]
    exact hB'.symm

#print axioms extractPrefix_length
#print axioms extractPrefix_bit
#print axioms host_extract_modLocal
end
end PaperI.MFV
