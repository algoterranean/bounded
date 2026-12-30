import PaperII
import PowerWitness2620
namespace ATG.G2620
open ATG.PaperII
open ATG.G2604 (ell ell_le_iff)
def pack : Word→Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*pack bs
def unpackN : Nat→Nat→Word
  | 0,_ => []
  | k+1,n => (n%2==1)::unpackN k (n/2)
def unpack (n : Nat) := unpackN (ell n) n
theorem pack_bound (w : Word) : pack w<2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [pack,Nat.pow_succ] <;> omega
theorem pack_mark_lower (w : Word) : 2^w.length≤pack (w++[true]) := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [pack,Nat.pow_succ] <;> omega
theorem ell_pack_mark (w : Word) : ell (pack (w++[true]))=(w++[true]).length := by
  have hu:=pack_bound (w++[true])
  have hl:=pack_mark_lower w
  have h1 := (ell_le_iff _ _).mpr hu
  apply Nat.le_antisymm h1
  by_cases he : (w++[true]).length≤ell (pack (w++[true]))
  · exact he
  · have h2 : ell (pack (w++[true]))≤w.length := by simp at he;omega
    have h3 := (ell_le_iff _ _).mp h2
    omega
theorem unpack_pack (w : Word) : unpackN w.length (pack w)=w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [unpackN,pack,ih]
    have he : (1+2*pack bs)/2=pack bs := by omega
    rw [he]; exact ih
theorem unpack_mark (w : Word) : unpack (pack (w++[true]))=w++[true] := by
  unfold unpack
  rw [ell_pack_mark]
  exact unpack_pack _
def numericVal (p w : Nat) := RawParser.verify (unpack p) (unpack w)
theorem native_numeric_val (f a : Word) :
    numericVal (pack (f++[true])) (pack (a++[true]))=RawParser.verify (f++[true]) (a++[true]) := by
  simp [numericVal,unpack_mark]
theorem actual_marked_witness_bound (f a : Word)
    (h:RawParser.verify (f++[true]) (a++[true])=true) :
    pack (a++[true])<witnessBase (pack (f++[true])) := by
  have hl:=RawParser.verifying_assignment_bound _ _ h
  have hb:=pack_bound (a++[true])
  unfold witnessBase
  rw [ell_pack_mark]
  exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
theorem actual_first_native_witness_locator (f a : Word)
    (hv:RawParser.verify (f++[true]) (a++[true])=true)
    (least:∀ w<pack (a++[true]),numericVal (pack (f++[true])) w=false) :
    ell (locate (actualPredicate numericVal (pack (f++[true])))
      (2^(2*witnessBase (pack (f++[true])))))=
      witnessBase (pack (f++[true]))+pack (a++[true]) := by
  unfold actualPredicate
  apply witness_length
  · unfold witnessBase; exact Nat.two_pow_pos _
  · exact actual_marked_witness_bound f a hv
  · rw [native_numeric_val];exact hv
  · exact least
#print axioms unpack_mark
#print axioms actual_marked_witness_bound
#print axioms actual_first_native_witness_locator
end ATG.G2620
