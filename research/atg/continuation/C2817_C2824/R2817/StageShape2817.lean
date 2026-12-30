import PaperIIPCMSizeSynthesis
namespace R2817
open PaperI.Native ATG.PaperII PCMNativeCert

def phase (L : Nat) : Nat := 2*L+(2*L+1)*2^L
def elapsed (Ls : List Nat) : Nat := (Ls.map phase).sum

theorem elapsed_append (ls : List Nat) (L : Nat) :
    elapsed (ls++[L])=elapsed ls+phase L := by
  induction ls with
  | nil=>simp [elapsed]
  | cons a ls ih=>
    simp only [elapsed,List.cons_append,List.map_cons,List.sum_cons] at *
    omega

theorem elapsed_strict (ls : List Nat) (L : Nat) :
    elapsed ls<elapsed (ls++[L]) := by
  rw [elapsed_append]
  have hp : 0<phase L := by
    unfold phase
    have hpow : 0<2^L := Nat.pow_pos (by decide)
    have hmul : 0<(2*L+1)*2^L := Nat.mul_pos (by omega) hpow
    omega
  omega

theorem exact_phase_sum (L n : Nat) :
    (List.replicate n (2*L+1)).sum=n*(2*L+1) := by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.replicate_succ,Nat.succ_mul,Nat.add_comm]

/-- The true native packed trace size leaks raw input width linearly
even when the actual elapsed stage and machine rank are fixed. -/
theorem exact_raw_length_delta {q n delta t : Nat} {R R' : List Bits}
    {Z Z' : List WireRow}
    (h : (packedCodec .decision q n t).good (R,Z))
    (h' : (packedCodec .decision q (n+delta) t).good (R',Z')) :
    (packTrace .decision q (n+delta) t R' Z').length =
    (packTrace .decision q n t R Z).length+(t+1)*delta := by
  rw [packTrace_length h',packTrace_length h]
  simp only [tapes,outWidth]
  have hrow :
    q+2+(n+delta+2)+3*5*(t+1)+2*(if Kind.decision=Kind.search then t+1 else 0) =
    (q+2+(n+2)+3*5*(t+1)+2*(if Kind.decision=Kind.search then t+1 else 0))+delta := by omega
  rw [hrow,Nat.mul_add]
  omega

/-- Clock record SIZE ignores the input-dependent multiplication base.
Its actual contents are not claimed independent. -/
theorem clock_shape_independent (b b' t d : Nat) :
    (ConePack.encode (ClockRecord.rectangle b t d)).length =
    (ConePack.encode (ClockRecord.rectangle b' t d)).length := by
  rw [PCMSizeSynthesis.rect_encoded_length,PCMSizeSynthesis.rect_encoded_length]

#print axioms elapsed_append
#print axioms elapsed_strict
#print axioms exact_phase_sum
#print axioms exact_raw_length_delta
#print axioms clock_shape_independent
end R2817
