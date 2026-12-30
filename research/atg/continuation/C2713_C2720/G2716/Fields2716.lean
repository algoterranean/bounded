import Readout2716
namespace ATG.G2716.Fields
open ATG.G2716 ATG.G2708

theorem word_append (a b:List Bool):inputWord (a++b)=inputWord a+2^a.length*inputWord b := by
  induction a with
  | nil=>simp [inputWord]
  | cons x xs ih=>simp only [List.cons_append,inputWord,List.length_cons,ih,Nat.pow_succ];rw [Nat.mul_add];ac_rfl

theorem word_zeros (k:Nat):inputWord (List.replicate k false)=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [List.replicate_succ,inputWord,ih]

theorem data_length (k:Nat) (b:Bool):(dataRow (k+1) b).length=2*(k+3) := by simp [dataRow];omega

theorem marker_length (k:Nat):(marker k).length=2*(k+3) := by simp [marker];omega

theorem data_field (k:Nat) (b:Bool):inputWord (dataRow (k+1) b).reverse=b.toNat*2^(k+3) := by
  simp only [dataRow,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil]
  rw [word_append,word_append,word_zeros,word_zeros,List.length_replicate]
  simp [inputWord,Nat.mul_comm]

theorem marker_field (k:Nat):inputWord (marker k).reverse=3*2^(k+3) := by
  simp only [marker,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil]
  rw [word_append,word_append,word_zeros,word_zeros,List.length_replicate]
  simp [inputWord,Nat.mul_comm]

#print axioms word_append
#print axioms word_zeros
#print axioms data_length
#print axioms marker_length
#print axioms data_field
#print axioms marker_field
end ATG.G2716.Fields
